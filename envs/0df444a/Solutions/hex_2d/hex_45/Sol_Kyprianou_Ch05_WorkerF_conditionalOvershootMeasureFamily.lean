-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.conditionalOvershootMeasureFamily
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T08:58:50.471487+00:00
-- url     : https://prove2.me/submissions/14bdfd14-240a-4ce1-9a0b-b29edba25a44

import Theorems.hex_46.hex_c6.Thm_Kyprianou_Ch05_WorkerF_killedOvershootAE
import Theorems.hex_b3.hex_cf.Thm_Kyprianou_Ch05_WorkerF_killedOvershootNonnegative
import Theorems.hex_57.hex_b5.Thm_Kyprianou_Ch05_WorkerF_normalizedPushforwardProbability
import Theorems.hex_59.hex_07.Thm_Kyprianou_Ch05_WorkerF_normalizedPushforwardSupport
import Theorems.hex_00.hex_54.Thm_Kyprianou_Ch05_WorkerF_normalizedPushforwardApply
import Theorems.hex_71.hex_9a.Thm_Kyprianou_Ch05_WorkerF_normalizedPushforwardIntegral
import Theorems.hex_59.hex_3f.Thm_Kyprianou_Ch05_WorkerF_nonnegativeSupportLaplaceENN
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_35.hex_dc.Def_Kyprianou_Ch05_TailRatioClassL
import Mathlib.MeasureTheory.Measure.FiniteMeasure
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch05
set_option autoImplicit false

/-- Represent the conditional overshoot law by a normalized restricted pushforward, with a harmless Dirac law at negative levels. Its mass, support, tails and Laplace transforms have the exact required identities. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : NNReal → Ω → ℝ) (death : Ω → WithTop NNReal) (eta : ℝ)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hp : ∀ x : ℝ, 0 ≤ x → 0 < (P {w | PassageFinite Y death x w}).toReal) :
    ∃ N : ℝ → FiniteMeasure ℝ,
      (∀ x, (N x).mass = 1) ∧
      (∀ x, (N x : Measure ℝ) (Iio 0) = 0) ∧
      (∀ x u : ℝ, 0 ≤ x →
        ((N x : Measure ℝ) (Ioi u)).toReal =
          (P {w | PassageFinite Y death x w ∧ u < passageOvershoot Y death x w}).toReal /
            (P {w | PassageFinite Y death x w}).toReal) ∧
      (∀ b x : ℝ, 0 ≤ b → 0 ≤ x →
        (∫⁻ z, ENNReal.ofReal (Real.exp (-b*z)) ∂(N x : Measure ℝ)) =
          ENNReal.ofReal (conditionalOvershootTransform P Y death b x)) := by
  classical
  let E (x : ℝ) : Set Ω := {w | PassageFinite Y death x w}
  let f (x : ℝ) := passageOvershoot Y death x
  let M (x : ℝ) : Measure ℝ :=
    if 0 ≤ x then (P (E x))⁻¹ • Measure.map (f x) (P.restrict (E x))
    else Measure.dirac 0
  have hMx (x : ℝ) (hx : 0 ≤ x) :
      M x = (P (E x))⁻¹ • Measure.map (f x) (P.restrict (E x)) := if_pos hx
  have hpos (x : ℝ) (hx : 0 ≤ x) :
      IsProbabilityMeasure ((P (E x))⁻¹ • Measure.map (f x) (P.restrict (E x))) := by
    obtain ⟨hE,hF⟩ := WorkerF.killedOvershootAE P Y death eta x hKilled hx
    apply WorkerF.normalizedPushforwardProbability P (E x) (f x)
      (hF.mono_measure Measure.restrict_le_self)
    · exact fun h => (ne_of_gt (hp x hx)) (by rw [show P (E x) = 0 from h, ENNReal.toReal_zero])
    · exact measure_ne_top P _
  have hM (x : ℝ) : IsProbabilityMeasure (M x) := by
    by_cases hx : 0 ≤ x
    · simpa [M,hx] using hpos x hx
    · simp only [M,if_neg hx]
      infer_instance
  let N (x : ℝ) : FiniteMeasure ℝ := ⟨M x, by
    letI := hM x
    infer_instance⟩
  have hs (x : ℝ) : M x (Iio 0) = 0 := by
    by_cases hx : 0 ≤ x
    · obtain ⟨hE,hF⟩ := WorkerF.killedOvershootAE P Y death eta x hKilled hx
      have hn := WorkerF.killedOvershootNonnegative P Y death eta x hKilled hx
      rw [hMx x hx]
      apply WorkerF.normalizedPushforwardSupport P (E x) (f x)
        (hF.mono_measure Measure.restrict_le_self)
      exact (ae_restrict_iff'₀ hE).2 hn
    · simp [M,hx,measurableSet_Iio]
  refine ⟨N,?_,hs,?_,?_⟩
  · intro x
    letI := hM x
    change (M x univ).toNNReal = 1
    simp
  · intro x u hx
    obtain ⟨hE,hF⟩ := WorkerF.killedOvershootAE P Y death eta x hKilled hx
    change (M x (Ioi u)).toReal = _
    rw [hMx x hx]
    exact WorkerF.normalizedPushforwardApply P (E x) (f x) (Ioi u)
      hE (hF.mono_measure Measure.restrict_le_self) measurableSet_Ioi
  · intro b x hb hx
    letI := hM x
    obtain ⟨hE,hF⟩ := WorkerF.killedOvershootAE P Y death eta x hKilled hx
    change (∫⁻ z, ENNReal.ofReal (Real.exp (-b*z)) ∂M x) = _
    rw [WorkerF.nonnegativeSupportLaplaceENN (M x) b hb (hs x), hMx x hx,
      WorkerF.normalizedPushforwardIntegral P (E x) (f x) b
        (hF.mono_measure Measure.restrict_le_self)]
    rfl
