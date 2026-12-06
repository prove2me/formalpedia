-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.rawExtendedInfimum
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T21:09:16.325715+00:00
-- url     : https://prove2.me/submissions/a8361d9c-ce96-4be1-80f7-b6f43f597441

import Theorems.hex_97.hex_0a.Thm_Kyprianou_Ch08_StageB_rawPathInclusiveDepthObservable
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal Topology
set_option autoImplicit false

/-- A measurable raw-path observable for actual running infima at any
finite or infinite horizon, on right-continuous paths for which the
indicated infimum is finite. The infinite horizon uses natural horizons. -/
theorem solution : ∃ J : (ℝ≥0 → ℝ) × WithTop ℝ≥0 → ℝ, Measurable J ∧
    ∀ f : ℝ≥0 → ℝ, f 0 = 0 →
      (∀ t, ContinuousWithinAt f (Ici t) t) →
      (∀ T : ℝ≥0, BddBelow {y : ℝ | ∃ t : ℝ≥0, t ≤ T ∧ y = f t}) →
      ∀ R : WithTop ℝ≥0, BddBelow (f '' {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ R}) →
      J (f,R) = sInf (f '' {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ R}) := by
  obtain ⟨G,hG,hG_eq⟩ := Kyprianou.Ch08.StageB.rawPathInclusiveDepthObservable
  let A := fun p : (ℝ≥0 → ℝ) × WithTop ℝ≥0 =>
    -G (p.1, (fun r : ℝ≥0 => (r : ℝ)) (p.2.untopD (0 : ℝ≥0)))
  let B := fun p : (ℝ≥0 → ℝ) × WithTop ℝ≥0 => ⨅ n : ℕ, -G (p.1, (n : ℝ))
  let J := {p : (ℝ≥0 → ℝ) × WithTop ℝ≥0 | p.2 = ⊤}.piecewise B A
  have hA : Measurable A :=
    (hG.comp (measurable_fst.prodMk
      (NNReal.continuous_coe.measurable.comp (measurable_snd.untopD (0 : ℝ≥0))))).neg
  have hB : Measurable B :=
    Measurable.iInf fun n => (hG.comp (measurable_fst.prodMk measurable_const)).neg
  have hJ : Measurable J := hB.ite ((measurableSet_singleton _).preimage measurable_snd) hA
  refine ⟨J, hJ, ?_⟩
  intro f h0 hright hcompact R hBdd
  induction R using WithTop.recTopCoe with
  | coe T =>
    simp only [J, A, piecewise, mem_setOf_eq, WithTop.coe_ne_top, if_false, WithTop.untopD_coe]
    rw [hG_eq f h0 hright hcompact ((T : ℝ≥0) : ℝ), neg_neg]
    congr 1
    ext y
    simp only [Real.toNNReal_coe, mem_setOf_eq, mem_image, WithTop.coe_le_coe]
    exact exists_congr fun t =>
      ⟨fun h => ⟨h.1,h.2.symm⟩, fun h => ⟨h.1,h.2.symm⟩⟩
  | top =>
    simp only [J, B, piecewise, mem_setOf_eq, if_true, le_top, setOf_true, image_univ]
    have hEq (n : ℕ) : -G (f,(n : ℝ)) =
        sInf {y : ℝ | ∃ t : ℝ≥0, t ≤ (n : ℝ≥0) ∧ y = f t} := by
      rw [hG_eq f h0 hright hcompact (n : ℝ), neg_neg, Real.toNNReal_natCast]
    simp_rw [hEq]
    have hg : BddBelow (range f) := by simpa only [le_top, setOf_true, image_univ] using hBdd
    have hlow (n : ℕ) : sInf (range f) ≤
        sInf {y : ℝ | ∃ t : ℝ≥0, t ≤ (n : ℝ≥0) ∧ y = f t} := by
      have hne : ({y : ℝ | ∃ t : ℝ≥0, t ≤ (n : ℝ≥0) ∧ y = f t}).Nonempty :=
        ⟨f 0, 0, zero_le, rfl⟩
      apply le_csInf hne
      rintro _ ⟨t, ht, rfl⟩
      exact csInf_le hg ⟨t,rfl⟩
    apply le_antisymm _ (le_ciInf hlow)
    apply le_csInf (range_nonempty f)
    rintro _ ⟨t,rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_ge t
    apply ciInf_le_of_le _ n (csInf_le (hcompact (n : ℝ≥0)) ⟨t,hn,rfl⟩)
    exact ⟨sInf (range f), fun _ ⟨k,hk⟩ => hk ▸ hlow k⟩
