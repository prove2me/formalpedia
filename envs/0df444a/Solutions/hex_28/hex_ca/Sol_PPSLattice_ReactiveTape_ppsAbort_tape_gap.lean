-- Prove2me | solution 1 for PPSLattice.ReactiveTape.ppsAbort_tape_gap
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T23:59:39.360042+00:00
-- url     : https://prove2.me/submissions/fcdc6736-5fcc-4858-bf03-1be953b37a38

import Definitions.hex_e8.hex_49.Def_PPSLattice_ReactiveTapePPS
import Theorems.hex_8b.hex_30.Thm_PPSLattice_EventApprox_bind_point

set_option autoImplicit false
set_option maxHeartbeats 2000000
open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open Polynomial
open scoped ENNReal BigOperators
namespace PPSLattice

/-- Pointwise changes to a conditional acceptance probability are averaged by the outer law. -/
theorem bind_true_le_add_average {α : Type} (p : PMF α)
    (f g : α → PMF Bool) (error : α → ℝ≥0∞)
    (h : ∀ a, f a true ≤ g a true + error a) :
    (p.bind f) true ≤ (p.bind g) true + ∑' a, p a * error a := by
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro a
  rw [← mul_add]
  gcongr
  exact h a

/-- Uniform pointwise probability errors remain bounded by the same error after sampling. -/
theorem bind_true_le_add_uniform {α : Type} (p : PMF α) (f g : α → PMF Bool)
    (ε : ℝ≥0∞) (h : ∀ a, f a true ≤ g a true + ε) :
    (p.bind f) true ≤ (p.bind g) true + ε := by
  simpa only [ENNReal.tsum_mul_right, p.tsum_coe, one_mul] using
    bind_true_le_add_average p f g (fun _ => ε) h

end PPSLattice
namespace PPSLattice
namespace ReactiveTape

theorem law_succ_eq (f : Step) (cfg : Config) (n : ℕ) (frame : Str) :
    law f cfg (n+1) frame = (compiledStepLaw f cfg frame).bind (resume (law f cfg n)) := by
  unfold law compiledStepLaw
  rw [PMF.bind_map]
  congr 1
  funext c
  unfold observe Function.comp
  dsimp only
  by_cases h : (f (cfg.1,frame,c)).1 = true <;> simp [resume,h]
theorem ppsAbort_step_eq (E : PPS) (A : RestrictedDec.Adversary)
    (lam N : ℕ) (crs msk : Str) (istar : ℕ) (payload : Bool) (reject : Str → Bool)
    (remaining : ℕ) (state input : Str) :
    ppsRunAbortQuery E A lam N crs msk istar payload reject (remaining+1) state input =
      (abortStep E A lam N crs msk istar payload reject remaining state input).bind
        (resumePPS (ppsRunAbortQuery E A lam N crs msk istar payload reject remaining)) := by
  unfold abortStep
  rw [ppsRunAbortQuery,PMF.bind_bind]
  apply congrArg (PMF.bind (A.activate lam state input))
  funext r
  cases decPMove r.2 with
  | guess b =>
    simp [fairStop,PMF.bind_map,resumePPS,Function.comp_def,PMF.bind_pure]
  | query i mu =>
    by_cases h : i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = lam
    · simp only [if_pos h,PMF.bind_bind]
      apply congrArg (PMF.bind (E.skEnc lam N crs msk i mu))
      funext ct
      split <;> simp [resumePPS]
    · simp only [if_neg h, PMF.pure_bind, resumePPS]
  | setS S =>
    by_cases h : S ⊆ Finset.Icc 1 N ∧ ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S))
    · simp only [if_pos h,PMF.bind_bind]
      apply congrArg (PMF.bind (E.kgen lam N crs msk S))
      funext sk
      cases remaining with
      | zero => simp [fairStop,PMF.bind_map,resumePPS,Function.comp_def,PMF.bind_pure]
      | succ n =>
        rw [PMF.bind_bind]
        apply congrArg (PMF.bind (A.activate lam r.1 sk))
        funext r'
        cases decPMove r'.2 <;> simp [fairStop,PMF.bind_map,resumePPS,Function.comp_def,PMF.bind_pure]
    · simp [h,fairStop,PMF.bind_map,resumePPS,Function.comp_def,PMF.bind_pure]
/-- Correctness of the shared folded machine reduces to the pointwise
accuracy of a compiled PPS step. This theorem propagates a symmetric
per-step error with the exact fuel factor. -/
theorem ppsAbort_tape_gap_checked (f : Step) (cfg : Config)
    (E : PPS) (A : RestrictedDec.Adversary)
    (lam N : ℕ) (crs msk : Str) (istar : ℕ) (payload : Bool) (reject : Str → Bool) (ε : ℝ≥0∞)
    (hStep : ∀ remaining state input,
      EventApprox (compiledStepLaw f cfg (ppsFrame (remaining+1) state input))
        ((abortStep E A lam N crs msk istar payload reject remaining state input).map (encodeOutcome remaining)) ε)
    (fuel : ℕ) (state input : Str) :
    (law f cfg fuel (ppsFrame fuel state input)) true ≤
       (ppsRunAbortQuery E A lam N crs msk istar payload reject fuel state input) true + (fuel : ℝ≥0∞)*ε ∧
    (ppsRunAbortQuery E A lam N crs msk istar payload reject fuel state input) true ≤
       (law f cfg fuel (ppsFrame fuel state input)) true + (fuel : ℝ≥0∞)*ε := by
  induction fuel generalizing state input with
  | zero => simp [law,ppsRunAbortQuery]
  | succ fuel ih =>
    let actual := compiledStepLaw f cfg (ppsFrame (fuel+1) state input)
    let ideal := abortStep E A lam N crs msk istar payload reject fuel state input
    let actualTest := resume (law f cfg fuel)
    let idealTest := resumePPS (ppsRunAbortQuery E A lam N crs msk istar payload reject fuel)
    let loss : ℝ≥0∞ := (fuel : ℝ≥0∞)*ε
    have hLocal (x : PPSOutcome) :
        (actualTest (encodeOutcome fuel x)) true ≤ (idealTest x) true+loss ∧
        (idealTest x) true ≤ (actualTest (encodeOutcome fuel x)) true+loss := by
      rcases x with b | ⟨s,w⟩
      · exact ⟨le_self_add,le_self_add⟩
      · exact ih s w
    have hUpper :
        ((ideal.map (encodeOutcome fuel)).bind actualTest) true ≤ (ideal.bind idealTest) true+loss := by
      rw [PMF.bind_map]
      exact bind_true_le_add_uniform _ _ _ _ (fun x => (hLocal x).1)
    have hLower :
        (ideal.bind idealTest) true ≤ ((ideal.map (encodeOutcome fuel)).bind actualTest) true+loss := by
      rw [PMF.bind_map]
      exact bind_true_le_add_uniform _ _ _ _ (fun x => (hLocal x).2)
    have h := hStep fuel state input
    have h₁ := h.bind_point actualTest true
    have hSymm : EventApprox ((ideal.map (encodeOutcome fuel))) actual ε :=
      fun S => ⟨(h S).2,(h S).1⟩
    have h₂ := hSymm.bind_point actualTest true
    rw [law_succ_eq,ppsAbort_step_eq]
    change (actual.bind actualTest) true ≤ (ideal.bind idealTest) true+_ ∧
      (ideal.bind idealTest) true ≤ (actual.bind actualTest) true+_
    have hLoss : ((fuel+1 : ℕ) : ℝ≥0∞)*ε = loss+ε := by simp [loss,add_mul]
    constructor
    · calc
        _ ≤ ((ideal.map (encodeOutcome fuel)).bind actualTest) true+ε := h₁
        _ ≤ (ideal.bind idealTest) true+loss+ε := add_le_add hUpper le_rfl
        _ = _ := by rw [hLoss,add_assoc]
    · calc
        _ ≤ ((ideal.map (encodeOutcome fuel)).bind actualTest) true+loss := hLower
        _ ≤ (actual.bind actualTest) true+ε+loss := add_le_add h₂ le_rfl
        _ = _ := by rw [hLoss,add_assoc,add_comm ε loss]

end ReactiveTape
end PPSLattice


namespace PPSLattice.ReactiveTape
end PPSLattice.ReactiveTape
open PPSLattice PPSLattice.ReactiveTape in
theorem solution (f : Step) (cfg : Config)
    (E : PPS) (A : RestrictedDec.Adversary)
    (lam N : ℕ) (crs msk : Str) (istar : ℕ) (payload : Bool) (reject : Str → Bool) (ε : ℝ≥0∞)
    (hStep : ∀ remaining state input,
      EventApprox (compiledStepLaw f cfg (ppsFrame (remaining+1) state input))
        ((abortStep E A lam N crs msk istar payload reject remaining state input).map (encodeOutcome remaining)) ε)
    (fuel : ℕ) (state input : Str) :
    (law f cfg fuel (ppsFrame fuel state input)) true ≤
       (ppsRunAbortQuery E A lam N crs msk istar payload reject fuel state input) true + (fuel : ℝ≥0∞)*ε ∧
    (ppsRunAbortQuery E A lam N crs msk istar payload reject fuel state input) true ≤
       (law f cfg fuel (ppsFrame fuel state input)) true + (fuel : ℝ≥0∞)*ε :=
  PPSLattice.ReactiveTape.ppsAbort_tape_gap_checked f cfg E A lam N crs msk istar payload reject ε hStep fuel state input
