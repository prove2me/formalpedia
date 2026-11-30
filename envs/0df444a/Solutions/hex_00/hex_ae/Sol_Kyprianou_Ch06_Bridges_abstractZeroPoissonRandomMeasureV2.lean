-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.abstractZeroPoissonRandomMeasureV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:10:19.052323+00:00
-- url     : https://prove2.me/submissions/c60e7cf4-e4e4-4417-875e-93cce3be14ca

import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Independence.Basic
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option autoImplicit false

/-- The constant zero random measure is an abstract Poisson random measure
of zero intensity on any measurable mark space. -/
theorem solution {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) [IsProbabilityMeasure P] :
    Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P (0 : Measure E)
      (fun _ : Omega => 0) := by
  classical
  have hzero : poissonMeasure 0 = Measure.dirac (0 : Nat) := by
    refine Measure.ext_of_singleton fun n ↦ ?_
    rw [poissonMeasure_singleton, Measure.dirac_apply' 0 (measurableSet_singleton n)]
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, NNReal.coe_zero]
      rw [if_neg (fun h ↦ hn h.symm)]
      simp [zero_pow hn]

  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro A _
    exact measurable_const
  · intro A _ _
    exact Filter.Eventually.of_forall fun _ => ⟨0,by simp⟩
  · intro A _ _
    change P.map (fun _ : Omega => (0 : ENNReal)) =
      (poissonMeasure 0).map (Nat.cast : Nat → ENNReal)
    rw [hzero]
    ext B hB
    have hc : Measurable (Nat.cast : Nat → ENNReal) := measurable_of_countable _
    rw [Measure.map_apply measurable_const hB, Measure.map_apply hc hB,
      Measure.dirac_apply' _ (hc hB)]
    by_cases h0 : (0 : ENNReal) ∈ B <;> simp [h0]
  · intro A _ h
    change (0 : ENNReal) = ⊤ at h
    contradiction
  · intro i _ A _ _
    apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro S B hB
    by_cases h : ∀ j ∈ S, (0 : ENNReal) ∈ B j
    · have he : (⋂ j ∈ S, (fun _ : Omega => (0 : ENNReal)) ⁻¹' B j) = univ := by
        ext w
        simp only [mem_iInter,mem_preimage,mem_univ]
        exact iff_true_intro h
      rw [show (⋂ j ∈ S, (fun _ : Omega => (0 : Measure E) (A j)) ⁻¹' B j) = univ from he]
      rw [measure_univ]
      symm
      apply Finset.prod_eq_one
      intro j hj
      have hj' : (fun _ : Omega => (0 : ENNReal)) ⁻¹' B j = univ := by
        ext w
        simp [h j hj]
      change P ((fun _ : Omega => (0 : ENNReal)) ⁻¹' B j) = 1
      rw [hj',measure_univ]
    · push_neg at h
      obtain ⟨j,hj,hB'⟩ := h
      have he : (⋂ k ∈ S, (fun _ : Omega => (0 : ENNReal)) ⁻¹' B k) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro w hw
        exact hB' (mem_iInter.mp (mem_iInter.mp hw j) hj)
      rw [show (⋂ k ∈ S, (fun _ : Omega => (0 : Measure E) (A k)) ⁻¹' B k) = ∅ from he,
        measure_empty]
      symm
      apply Finset.prod_eq_zero hj
      change P ((fun _ : Omega => (0 : ENNReal)) ⁻¹' B j) = 0
      have hh : (fun _ : Omega => (0 : ENNReal)) ⁻¹' B j = ∅ := by
        ext w
        simp [hB']
      rw [hh,measure_empty]
  · exact Filter.Eventually.of_forall fun _ _ _ => Or.inl ⟨0,by simp⟩
