-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.reflectedInfStrictClockCountablePairsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:32:53.538539+00:00
-- url     : https://prove2.me/submissions/776c7f96-6ed0-4f6a-963e-5de05a86f95d

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Set Topology Kyprianou.Ch08
open scoped Classical NNReal ENNReal
set_option autoImplicit false

private theorem strictInfReflectionIff {f : ℝ≥0 → ℝ}
    (bnd : ∀ t : ℝ≥0, BddBelow {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = f s})
    (x a : ℝ) (ha : 0 < a) (t : ℝ≥0) :
    a < reflectAtInf (fun s (_ : Unit) => f s) x t () ↔
      a < f t + x ∨ ∃ s : ℝ≥0, s < t ∧ a < f t - f s := by
  let R : Set ℝ := {z | ∃ s : ℝ≥0, s ≤ t ∧ z = f s}
  have hR : R.Nonempty := ⟨f 0, 0, zero_le, rfl⟩
  change (a < f t - min (sInf R) (-x)) ↔ _
  constructor
  · intro h
    have hmin : min (sInf R) (-x) < f t - a := by linarith
    rcases min_lt_iff.mp hmin with hl | hx
    · obtain ⟨z, ⟨s, hst, hsz⟩, hz⟩ := (csInf_lt_iff (bnd t) hR).1 hl
      have hgap : a < f t - f s := by rw [hsz] at hz; linarith
      refine Or.inr ⟨s, lt_of_le_of_ne hst ?_, hgap⟩
      intro he
      subst s
      rw [sub_self] at hgap
      exact (not_lt_of_ge ha.le) hgap
    · exact Or.inl (by linarith)
  · intro h
    have hmin : min (sInf R) (-x) < f t - a := by
      apply min_lt_iff.mpr
      rcases h with h | ⟨s, hst, h⟩
      · exact Or.inr (by linarith)
      · exact Or.inl ((csInf_le (bnd t) ⟨s, hst.le, rfl⟩).trans_lt (by linarith))
    linarith

private theorem strictDensePairBefore {f : ℝ≥0 → ℝ}
    (hf : ∀ u, ContinuousWithinAt f (Ici u) u) {S : Set ℝ≥0} (hS : Dense S)
    {a : ℝ} {s t b : ℝ≥0} (hst : s < t) (htb : t < b) (hx : a < f t - f s) :
    ∃ u v : S, u.1 < v.1 ∧ v.1 < b ∧ a < f v.1 - f u.1 := by
  have hus : {z | a < f t - f z} ∈ 𝓝[>] s :=
    (continuousWithinAt_const.sub ((hf s).mono Ioi_subset_Ici_self)).tendsto (Ioi_mem_nhds hx)
  obtain ⟨d, hd, hd'⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset hst).1 hus
  obtain ⟨u, huS, huI⟩ := hS.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hd.1)
  have hut : u < t := huI.2.trans_le hd.2
  have hutx : a < f t - f u := hd' huI
  have hvt : {z | a < f z - f u} ∈ 𝓝[>] t :=
    (((hf t).mono Ioi_subset_Ici_self).sub continuousWithinAt_const).tendsto (Ioi_mem_nhds hutx)
  obtain ⟨e, he, he'⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset htb).1 hvt
  obtain ⟨v, hvS, hvI⟩ := hS.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr he.1)
  exact ⟨⟨u, huS⟩, ⟨v, hvS⟩, hut.trans hvI.1, hvI.2.trans_le he.2, he' hvI⟩

theorem solution (S : Set ℝ≥0) [Countable S] (hS : Dense S) (x a : ℝ) (ha : 0 < a) :
    let R : (S → ℝ) → WithTop ℝ≥0 := fun z =>
      ⨅ v : S, if 0 < v.1 ∧ (a < z v + x ∨ ∃ u : S, u.1 < v.1 ∧ a < z v - z u) then
        (v.1 : WithTop ℝ≥0) else ⊤
    Measurable R ∧
      ∀ (f : ℝ≥0 → ℝ),
        (∀ t, ContinuousWithinAt f (Ici t) t) →
        (∀ t : ℝ≥0, BddBelow {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = f s}) →
        reflectedInfExit (fun t (_ : Unit) => f t) x a () = R (fun s => f s.1) := by
  classical
  dsimp only
  constructor
  · refine Measurable.iInf (fun v => Measurable.ite ?_ measurable_const measurable_const)
    by_cases hv : 0 < v.1
    · simp only [hv, true_and]
      have hU : {z : S → ℝ | ∃ u : S, u.1 < v.1 ∧ a < z v - z u} =
        ⋃ u : S, {z : S → ℝ | u.1 < v.1 ∧ a < z v - z u} := by ext z; simp
      change MeasurableSet ({z : S → ℝ | a < z v + x} ∪
        {z : S → ℝ | ∃ u : S, u.1 < v.1 ∧ a < z v - z u})
      rw [hU]
      refine (measurableSet_lt measurable_const ((measurable_pi_apply v).add measurable_const)).union ?_
      apply MeasurableSet.iUnion
      intro u
      by_cases h : u.1 < v.1
      · simpa only [h, true_and] using measurableSet_lt
          (measurable_const (a := a)) ((measurable_pi_apply v).sub (measurable_pi_apply u))
      · simp [h]
    · simp [hv]
  · intro f hf hb
    let C (v : S) := 0 < v.1 ∧ (a < f v.1 + x ∨ ∃ u : S, u.1 < v.1 ∧ a < f v.1 - f u.1)
    change tauPlus (reflectAtInf (fun t (_ : Unit) => f t) x) a () =
      ⨅ v : S, if C v then (v.1 : WithTop ℝ≥0) else ⊤
    unfold tauPlus
    refine le_antisymm (le_iInf fun v => ?_) (le_sInf ?_)
    · by_cases hv : C v
      · rw [if_pos hv]
        have h : a < f v.1 + x ∨ ∃ s : ℝ≥0, s < v.1 ∧ a < f v.1 - f s := by
          rcases hv.2 with hh | ⟨u, hu, hp⟩
          · exact Or.inl hh
          · exact Or.inr ⟨u.1, hu, hp⟩
        exact sInf_le ⟨v.1, hv.1, rfl, (strictInfReflectionIff hb x a ha v.1).2 h⟩
      · rw [if_neg hv]
        exact le_top
    · rintro _ ⟨t, ht, rfl, hcross⟩
      by_contra! hn
      obtain ⟨z, htz, hz⟩ := exists_between hn
      obtain ⟨b, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hz)
      have htb := WithTop.coe_lt_coe.mp htz
      have hFound : ∃ v : S, v.1 < b ∧ C v := by
        rcases (strictInfReflectionIff hb x a ha t).1 hcross with hx | ⟨s, hst, hs⟩
        · have hvt : {z | a < f z + x} ∈ 𝓝[>] t :=
            (((hf t).mono Ioi_subset_Ici_self).add continuousWithinAt_const).tendsto (Ioi_mem_nhds hx)
          obtain ⟨e, he, he'⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset htb).1 hvt
          obtain ⟨v, hvS, hvI⟩ := hS.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr he.1)
          exact ⟨⟨v, hvS⟩, hvI.2.trans_le he.2, ht.trans hvI.1, Or.inl (he' hvI)⟩
        · obtain ⟨u, v, huv, hvb, hpair⟩ := strictDensePairBefore hf hS hst htb hs
          exact ⟨v, hvb, (zero_le : 0 ≤ u.1).trans_lt huv, Or.inr ⟨u, huv, hpair⟩⟩
      obtain ⟨v, hvb, hC⟩ := hFound
      have hI := iInf_le (fun v : S => if C v then (v.1 : WithTop ℝ≥0) else ⊤) v
      rw [if_pos hC] at hI
      exact (not_lt_of_ge hI) ((WithTop.coe_lt_coe.mpr hvb).trans hz)
