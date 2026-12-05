-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.firstZeroReturnAsStrictPostRuinUpcrossing
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:46:53.76435+00:00
-- url     : https://prove2.me/submissions/82b8d42e-201b-46eb-98f9-c2ce85a5ff49

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

open Filter Set
open scoped NNReal Topology
set_option autoImplicit false

private theorem upper_contact
    (f ell : ℝ≥0 → ℝ) (r a : ℝ≥0) (hr : f r < 0)
    (hRight : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hLeft : ∀ t, 0 < t → Tendsto f (𝓝[<] t) (𝓝 (ell t)))
    (hNoPos : ∀ t, 0 < t → f t ≤ ell t)
    (ha : sInf {t : WithTop ℝ≥0 | ∃ u : ℝ≥0,
      r < u ∧ (u : WithTop ℝ≥0) = t ∧ 0 < f u} = (a : WithTop ℝ≥0)) :
    r < a ∧ f a = 0 := by
  let U : Set (WithTop ℝ≥0) := {t | ∃ u : ℝ≥0,
    r < u ∧ (u : WithTop ℝ≥0) = t ∧ 0 < f u}
  change sInf U = _ at ha
  have hra : r ≤ a := by
    have h : (r : WithTop ℝ≥0) ≤ sInf U := by
      apply le_sInf
      rintro t ⟨u, hu, rfl, hfu⟩
      exact WithTop.coe_le_coe.mpr hu.le
    rw [ha] at h
    exact WithTop.coe_le_coe.mp h
  have hmin (t : ℝ≥0) (ht : r < t) (hpos : 0 < f t) : a ≤ t := by
    have h := sInf_le (s := U) (show (t : WithTop ℝ≥0) ∈ U from ⟨t, ht, rfl, hpos⟩)
    rwa [ha, WithTop.coe_le_coe] at h
  have hNear (e : ℝ≥0) (he : 0 < e) :
      ∃ t : ℝ≥0, a ≤ t ∧ t < a + e ∧ 0 < f t := by
    have hlt : sInf U < ((a + e : ℝ≥0) : WithTop ℝ≥0) := by
      rw [ha, WithTop.coe_lt_coe]
      exact lt_add_of_pos_right a he
    obtain ⟨t, ht, htt⟩ := sInf_lt_iff.mp hlt
    obtain ⟨u, hu, rfl, hpos⟩ := ht
    exact ⟨u, hmin u hu hpos, WithTop.coe_lt_coe.mp htt, hpos⟩
  have hfa : 0 ≤ f a := by
    by_contra! hn
    obtain ⟨δ, hδ, hb⟩ :=
      Metric.continuousWithinAt_iff.mp (hRight a) (-f a) (neg_pos.mpr hn)
    let e : ℝ≥0 := ⟨δ, hδ.le⟩
    obtain ⟨t, hat, hte, htp⟩ := hNear e hδ
    have htD : dist t a < δ := by
      change dist (t : ℝ) (a : ℝ) < δ
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hat))]
      have htmp : (t : ℝ) < (a : ℝ) + δ := by exact_mod_cast hte
      linarith
    have hfD := hb (show t ∈ Ici a from hat) htD
    rw [Real.dist_eq] at hfD
    linarith [(abs_lt.mp hfD).2]
  have hra' : r < a := lt_of_le_of_ne hra (by
    intro h
    subst a
    exact (not_lt.mpr hfa) hr)
  have ha0 : 0 < a := zero_le.trans_lt hra'
  have : NeBot (𝓝[<] a) := nhdsLT_neBot_of_exists_lt ⟨r, hra'⟩
  have hella : ell a ≤ 0 := by
    apply le_of_tendsto (hLeft a ha0)
    filter_upwards [Ioo_mem_nhdsLT hra'] with t ht
    exact le_of_not_gt (fun hpos => (not_le.mpr ht.2) (hmin t ht.1 hpos))
  exact ⟨hra', le_antisymm ((hNoPos a ha0).trans hella) hfa⟩

/-- If no positive-time zero occurs before a given strictly negative
    reserve, the first actual zero equals the next strict upcrossing
    from that reserve. At a zero contact, immediate positive departure
    prevents a discrepancy between contact and crossing clocks. -/
theorem solution
    (f ell : ℝ≥0 → ℝ) (r : ℝ≥0) (hr : f r < 0)
    (hRight : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hLeft : ∀ t, 0 < t → Tendsto f (𝓝[<] t) (𝓝 (ell t)))
    (hNoPos : ∀ t, 0 < t → f t ≤ ell t)
    (hDeparture : ∀ t, f t = 0 → ∃ e : ℝ≥0, 0 < e ∧
      ∀ u : ℝ≥0, 0 < u → u < e → 0 < f (t + u))
    (hPrior : ∀ t : ℝ≥0, 0 < t → f t = 0 → r ≤ t) :
    sInf {t : WithTop ℝ≥0 | ∃ u : ℝ≥0,
      0 < u ∧ (u : WithTop ℝ≥0) = t ∧ f u = 0} =
    sInf {t : WithTop ℝ≥0 | ∃ u : ℝ≥0,
      r < u ∧ (u : WithTop ℝ≥0) = t ∧ 0 < f u} := by
  let Z : Set (WithTop ℝ≥0) := {t | ∃ u : ℝ≥0,
    0 < u ∧ (u : WithTop ℝ≥0) = t ∧ f u = 0}
  let U : Set (WithTop ℝ≥0) := {t | ∃ u : ℝ≥0,
    r < u ∧ (u : WithTop ℝ≥0) = t ∧ 0 < f u}
  change sInf Z = sInf U
  apply le_antisymm
  · rcases eq_or_ne (sInf U) ⊤ with h | h
    · rw [h]
      exact le_top
    · obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp h
      obtain ⟨hra, hz⟩ := upper_contact f ell r a hr hRight hLeft hNoPos ha.symm
      rw [← ha]
      exact sInf_le (s := Z) ⟨a, zero_le.trans_lt hra, rfl, hz⟩
  · apply le_sInf
    rintro t ⟨u, hu, rfl, hzero⟩
    have hru : r < u := lt_of_le_of_ne (hPrior u hu hzero)
      (by intro h; subst u; exact (ne_of_lt hr) hzero)
    obtain ⟨e, he, hdep⟩ := hDeparture u hzero
    by_contra! h
    rcases eq_or_ne (sInf U) ⊤ with hb | hb
    · have hp : 0 < f (u + e/2) := hdep _ (by positivity) (half_lt_self he)
      have ht := sInf_le (s := U) (show ((u+e/2 : ℝ≥0) : WithTop ℝ≥0) ∈ U from
        ⟨_, hru.trans_le (le_add_of_nonneg_right zero_le), rfl, hp⟩)
      rw [hb] at ht
      exact (not_le.mpr (WithTop.coe_lt_top _)) ht
    · obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hb
      have hua : u < a := by
        rw [← ha, WithTop.coe_lt_coe] at h
        exact h
      let η : ℝ≥0 := min (e/2) ((a-u)/2)
      have hη0 : 0 < η := lt_min (by positivity) (by
        have h := tsub_pos_iff_lt.mpr hua
        positivity)
      have hηe : η < e := (min_le_left _ _).trans_lt (half_lt_self he)
      have hηa : η < a-u := (min_le_right _ _).trans_lt (half_lt_self (tsub_pos_iff_lt.mpr hua))
      have hup := (sInf_le (s := U) (show ((u+η : ℝ≥0) : WithTop ℝ≥0) ∈ U from
        ⟨_, hru.trans_le (le_add_of_nonneg_right zero_le), rfl, hdep _ hη0 hηe⟩))
      rw [← ha, WithTop.coe_le_coe] at hup
      have hlt : u + η < a := by
        calc
          u + η < u + (a-u) := add_lt_add_right hηa u
          _ = a := add_tsub_cancel_of_le hua.le
      exact (not_le.mpr hlt) hup
