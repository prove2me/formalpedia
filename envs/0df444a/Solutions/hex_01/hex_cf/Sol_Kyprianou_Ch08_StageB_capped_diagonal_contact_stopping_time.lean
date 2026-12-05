-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.capped_diagonal_contact_stopping_time
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:35:28.259556+00:00
-- url     : https://prove2.me/submissions/1c01bba6-91ad-4d53-be54-afc0c551be70

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_56.hex_a9.Thm_AvramDividend_Classical_avram_gbB31_generic_capped_closed_hit_isStoppingTime
import Mathlib.Topology.Order.Compact

set_option autoImplicit false
set_option maxHeartbeats 80000
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Kyprianou.Ch08

/-- Localize the record-contact event by a positive deterministic delay
and a finite cap. If a contact occurs in the window before the cap,
the capped closed-set stopping time is itself a positive record contact. -/
theorem solution
    {Ω : Type} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
    (hB : Adapted F B) (hM : Adapted F (runningSup B))
    (hBC : ∀ w, Continuous (fun t => B t w))
    (hMC : ∀ w, Continuous (fun t => runningSup B t w))
    (S : Set ℝ≥0) (hS : S.Countable) (hDense : Dense S) (h0 : (0 : ℝ≥0) ∈ S)
    (δ N : ℝ≥0) :
    let U (t : ℝ≥0) (w : Ω) : ℝ :=
      -|B t w - (t : ℝ)| - |runningSup B t w - B t w| - max ((δ : ℝ) - (t : ℝ)) 0
    let τ (w : Ω) := sInf ((Icc 0 N ∩ (fun t => U t w) ⁻¹' Ici 0) ∪ {N})
    MeasureTheory.IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0)) ∧
    ∀ (w : Ω) (t : ℝ≥0), δ ≤ t → t < N →
      B t w = runningSup B t w → B t w = (t : ℝ) →
      δ ≤ τ w ∧ τ w ≤ t ∧
      B (τ w) w = runningSup B (τ w) w ∧ B (τ w) w = (τ w : ℝ) := by
  intro U τ
  have hU : Adapted F U := by
    intro t
    have hp : @Measurable Ω (ℝ × ℝ) (F t) inferInstance
        (fun w => (B t w, runningSup B t w)) := (hB t).prodMk (hM t)
    have hG : Measurable (fun z : ℝ × ℝ =>
        -|z.1 - (t : ℝ)| - |z.2 - z.1| - max ((δ : ℝ) - (t : ℝ)) 0) := by fun_prop
    exact hG.comp hp
  have hUC (w : Ω) : Continuous (fun t => U t w) := by
    change Continuous (fun t : ℝ≥0 =>
      -|B t w - (t : ℝ)| - |runningSup B t w - B t w| - max ((δ : ℝ) - (t : ℝ)) 0)
    exact (((hBC w).sub NNReal.continuous_coe).abs.neg.sub
      (((hMC w).sub (hBC w)).abs)).sub ((continuous_const.sub NNReal.continuous_coe).max continuous_const)
  refine ⟨?_, ?_⟩
  · exact AvramDividend.Classical.avram_gbB31_generic_capped_closed_hit_isStoppingTime
      U hU (fun w t => (hUC w).continuousWithinAt)
      (fun w t => (hUC w).continuousOn.upperSemicontinuousOn) S hS hDense h0 N 0
  · intro w t hδ htN hBt hBt'
    let K := (Icc (0 : ℝ≥0) N ∩ (fun t => U t w) ⁻¹' Ici (0 : ℝ)) ∪ {N}
    have hK : IsCompact K :=
      (isCompact_Icc.inter_right (isClosed_Ici.preimage (hUC w))).union isCompact_singleton
    have hKN : N ∈ K := Or.inr rfl
    have hKt : t ∈ K := by
      apply Or.inl
      refine ⟨⟨bot_le, htN.le⟩, ?_⟩
      have hδr : (δ : ℝ) ≤ (t : ℝ) := by exact_mod_cast hδ
      change 0 ≤ -|B t w - (t : ℝ)| - |runningSup B t w - B t w| - max ((δ : ℝ) - (t : ℝ)) 0
      simp only [← hBt, hBt', sub_self, abs_zero, neg_zero, sub_zero,
        max_eq_right (sub_nonpos.mpr hδr), le_refl]
    have hle : τ w ≤ t := csInf_le ⟨0, fun _ _ => bot_le⟩ hKt
    have hmem : τ w ∈ K := hK.sInf_mem ⟨N, hKN⟩
    have hN : τ w ≠ N := ne_of_lt (hle.trans_lt htN)
    have hτK : τ w ∈ Icc (0 : ℝ≥0) N ∩ (fun t => U t w) ⁻¹' Ici (0 : ℝ) :=
      hmem.resolve_right hN
    have hG : 0 ≤ -|B (τ w) w - (τ w : ℝ)| -
      |runningSup B (τ w) w - B (τ w) w| - max ((δ : ℝ) - (τ w : ℝ)) 0 := hτK.2
    have hdel : (δ : ℝ) - (τ w : ℝ) ≤ max ((δ : ℝ) - (τ w : ℝ)) 0 := le_max_left _ _
    have hmax : 0 ≤ max ((δ : ℝ) - (τ w : ℝ)) 0 := le_max_right _ _
    have h1 : |B (τ w) w - (τ w : ℝ)| = 0 := by
      linarith [abs_nonneg (B (τ w) w - (τ w : ℝ)),
        abs_nonneg (runningSup B (τ w) w - B (τ w) w)]
    have h2 : |runningSup B (τ w) w - B (τ w) w| = 0 := by
      linarith [abs_nonneg (B (τ w) w - (τ w : ℝ)),
        abs_nonneg (runningSup B (τ w) w - B (τ w) w)]
    have h3 : (δ : ℝ) ≤ (τ w : ℝ) := by linarith
    exact ⟨by exact_mod_cast h3, hle,
      (sub_eq_zero.mp (abs_eq_zero.mp h2)).symm, sub_eq_zero.mp (abs_eq_zero.mp h1)⟩
