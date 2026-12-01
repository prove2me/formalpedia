-- Prove2me | solution 1 for Kyprianou.Ch06.firstMarkedArrivalAEMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T02:00:20.419155+00:00
-- url     : https://prove2.me/submissions/34539953-6528-4f7b-9c61-bfd9cf4dcba4

import Mathlib
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) (n : Measure E)
    (N : Omega → NNReal → Set E → Nat)
    (hPPP : Kyprianou.Ch06.IsMarkedPoissonPointProcess P n N)
    (A : Set E) (hA : MeasurableSet A) :
    AEMeasurable (fun omega =>
      sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
        {t : NNReal | 0 < t ∧ 0 < N omega t A})) P := by
  classical
  have hNm : ∀ t : NNReal, Measurable (fun ω => N ω t A) := fun t => hPPP.1 t A hA
  let τ' : Omega → WithTop NNReal := fun ω => ⨅ q : ℚ,
    if (0 : ℚ) < q ∧ 0 < N ω (Real.toNNReal q) A then ((Real.toNNReal q : ℝ≥0) : WithTop NNReal) else ⊤
  have hτ'm : Measurable τ' := by
    refine Measurable.iInf (fun q => ?_)
    by_cases hq : (0 : ℚ) < q
    · have hset : MeasurableSet {ω | 0 < N ω (Real.toNNReal q) A} :=
        measurableSet_lt measurable_const (hNm _)
      have : (fun ω => if (0 : ℚ) < q ∧ 0 < N ω (Real.toNNReal q) A then
          ((Real.toNNReal q : ℝ≥0) : WithTop NNReal) else ⊤) =
          fun ω => if ω ∈ {ω | 0 < N ω (Real.toNNReal q) A} then
            ((Real.toNNReal q : ℝ≥0) : WithTop NNReal) else ⊤ := by
        funext ω; simp [hq]
      rw [this]
      exact Measurable.ite hset measurable_const measurable_const
    · simp only [hq, false_and, if_false]; exact measurable_const
  refine ⟨τ', hτ'm, ?_⟩
  have hmono : ∀ᵐ ω ∂P, Monotone (fun t : NNReal => N ω t A) :=
    hPPP.2.1.mono (fun ω h => h.2.2 A)
  filter_upwards [hmono] with ω hω
  apply le_antisymm
  · -- τ ≤ τ'
    refine le_iInf (fun q => ?_)
    split_ifs with h
    · apply sInf_le
      exact ⟨Real.toNNReal q, ⟨Real.toNNReal_pos.mpr (by exact_mod_cast h.1), h.2⟩, rfl⟩
    · exact le_top
  · -- τ' ≤ τ
    apply le_sInf
    rintro _ ⟨t, ⟨ht0, htN⟩, rfl⟩
    by_contra hlt
    push_neg at hlt
    -- find a rational strictly between t and τ'
    obtain ⟨q, hq1, hq2⟩ : ∃ q : ℚ, (t : ℝ) < q ∧ ((Real.toNNReal q : ℝ≥0) : WithTop NNReal) < τ' ω := by
      by_cases htop : τ' ω = ⊤
      · obtain ⟨q, hq⟩ := exists_rat_gt (t : ℝ)
        exact ⟨q, hq, by rw [htop]; exact WithTop.coe_lt_top _⟩
      · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp htop
        rw [← hr] at hlt ⊢
        have htr : (t : ℝ) < r := by exact_mod_cast WithTop.coe_lt_coe.mp hlt
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn htr
        refine ⟨q, hq1, ?_⟩
        rw [WithTop.coe_lt_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by linarith [NNReal.coe_nonneg t])]
        exact hq2
    have hq0 : (0 : ℚ) < q := by
      have : (0 : ℝ) < q := lt_of_le_of_lt (NNReal.coe_nonneg t) hq1
      exact_mod_cast this
    have htq : t ≤ Real.toNNReal q := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by exact_mod_cast hq0.le)]; exact hq1.le
    have hNq : 0 < N ω (Real.toNNReal q) A := lt_of_lt_of_le htN (hω htq)
    have hle : τ' ω ≤ ((Real.toNNReal q : ℝ≥0) : WithTop NNReal) := by
      apply iInf_le_of_le q
      simp only [hq0, hNq, and_self, if_true]; exact le_rfl
    exact absurd (lt_of_le_of_lt hle hq2) (lt_irrefl _)
