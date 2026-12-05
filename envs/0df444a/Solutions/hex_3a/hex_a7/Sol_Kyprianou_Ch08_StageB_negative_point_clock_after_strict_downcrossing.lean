-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.negative_point_clock_after_strict_downcrossing
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:33:54.651612+00:00
-- url     : https://prove2.me/submissions/adff3300-46bd-427a-a28b-40ec7785c95f

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_d8.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_up_contact_from_below
import Mathlib.Data.ENNReal.Operations
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Filter MeasureTheory Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

/-- Starting after a strictly positive time when the reserve is nonpositive,
    the first exact point visit is the restart time plus the strict upper
    clock. Only an upward germ at the first actual point visit is required;
    a zero deficit at the restart is explicitly allowed. -/
theorem solution (f ell : ℝ≥0 → ℝ) (r : ℝ≥0) (hr0 : 0 < r) (hr : f r ≤ 0)
    (hRight : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hLeft : ∀ t, 0 < t → Tendsto f (𝓝[<] t) (𝓝 (ell t)))
    (hNoPos : ∀ t, 0 < t → f t ≤ ell t)
    (hPrior : ∀ t : ℝ≥0, 0 < t → f t = 0 → r ≤ t) :
    let T := hitNegative (fun t (_ : Unit) => f t) 0 ()
    (∀ a : ℝ≥0, T = (a : WithTop ℝ≥0) → ∀ e : ℝ≥0, 0 < e →
      ∃ t : ℝ≥0, 0 < t ∧ t < e ∧ 0 < f (a+t)) →
    T = (r : WithTop ℝ≥0) + tauPlus (fun t (_ : Unit) => f (r+t) - f r) (-f r) () := by
  intro T hGerm
  let Z : Set (WithTop ℝ≥0) := {t | ∃ u : ℝ≥0,
    0 < u ∧ (u : WithTop ℝ≥0) = t ∧ f u = 0}
  let U : Set (WithTop ℝ≥0) := {t | ∃ u : ℝ≥0,
    r < u ∧ (u : WithTop ℝ≥0) = t ∧ 0 < f u}
  have hT : T = sInf Z := by simp only [T, hitNegative, neg_zero, Z]
  have hrT : (r : WithTop ℝ≥0) ≤ T := by
    rw [hT]
    apply le_sInf
    rintro t ⟨u, hu, rfl, hzero⟩
    exact WithTop.coe_le_coe.mpr (hPrior u hu hzero)
  have hrU : (r : WithTop ℝ≥0) ≤ sInf U := by
    apply le_sInf
    rintro t ⟨u, hu, rfl, _⟩
    exact WithTop.coe_le_coe.mpr hu.le
  have hUpper : T ≤ sInf U := by
    by_cases hr' : f r = 0
    · have h0 : T ≤ (r : WithTop ℝ≥0) := by
        rw [hT]
        exact sInf_le (s := Z) ⟨r, hr0, rfl, hr'⟩
      exact h0.trans hrU
    · rcases eq_or_ne (sInf U) ⊤ with h | h
      · rw [h]; exact le_top
      · obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp h
        obtain ⟨hra, hz⟩ := strict_up_contact_from_below f ell r a
          (lt_of_le_of_ne hr hr') hRight hLeft hNoPos ha.symm
        rw [← ha, hT]
        exact sInf_le (s := Z) ⟨a, hr0.trans hra, rfl, hz⟩
  have hLower : sInf U ≤ T := by
    rcases eq_or_ne T ⊤ with h | h
    · rw [h]; exact le_top
    · obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp h
      have hra : r ≤ a := WithTop.coe_le_coe.mp (hrT.trans_eq ha.symm)
      by_contra! h
      rcases eq_or_ne (sInf U) ⊤ with hb | hb
      · obtain ⟨t, ht, _, hft⟩ := hGerm a ha.symm 1 zero_lt_one
        have hh : sInf U ≤ ((a+t : ℝ≥0) : WithTop ℝ≥0) :=
          sInf_le (s := U) ⟨a+t, hra.trans_lt (lt_add_of_pos_right _ ht), rfl, hft⟩
        rw [hb] at hh
        exact (not_le.mpr (WithTop.coe_lt_top _)) hh
      · obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hb
        have hab : a < b := by rwa [← ha, ← hb, WithTop.coe_lt_coe] at h
        obtain ⟨t, ht, htb, hft⟩ := hGerm a ha.symm (b-a) (tsub_pos_iff_lt.mpr hab)
        have hmem : ((a+t : ℝ≥0) : WithTop ℝ≥0) ∈ U :=
          ⟨a+t, hra.trans_lt (lt_add_of_pos_right _ ht), rfl, hft⟩
        have hb' : b ≤ a+t := by
          have h' := sInf_le hmem
          rwa [← hb, WithTop.coe_le_coe] at h'
        have hlt : a+t < b := by
          calc
            a+t < a+(b-a) := add_lt_add_right htb a
            _ = b := add_tsub_cancel_of_le hab.le
        exact (not_le.mpr hlt) hb'
  rw [le_antisymm hUpper hLower]
  let V : Set ℝ≥0∞ := {t | ∃ u : ℝ≥0, 0 < u ∧ (u : ℝ≥0∞) = t ∧ 0 < f (r+u)}
  have hv : tauPlus (fun t (_ : Unit) => f (r+t) - f r) (-f r) () = (sInf V : WithTop ℝ≥0) := by
    unfold tauPlus
    congr 1
    ext t
    constructor
    · rintro ⟨u, hu, rfl, hp⟩
      exact ⟨u, hu, rfl, by linarith⟩
    · rintro ⟨u, hu, rfl, hp⟩
      exact ⟨u, hu, rfl, by linarith⟩
  rw [hv]
  change sInf U = (r : ℝ≥0∞) + sInf V
  apply le_antisymm
  · rw [ENNReal.add_sInf]
    apply le_iInf₂
    rintro _ ⟨t, ht, rfl, hft⟩
    rw [← ENNReal.coe_add]
    exact sInf_le ⟨r+t, lt_add_of_pos_right _ ht, rfl, hft⟩
  · apply le_sInf
    rintro _ ⟨t, hrt, rfl, hft⟩
    let u := t-r
    have hru : r+u = t := add_tsub_cancel_of_le hrt.le
    have huv : (u : ℝ≥0∞) ∈ V := ⟨u, tsub_pos_iff_lt.mpr hrt, rfl, hru.symm ▸ hft⟩
    calc
      _ ≤ (r : ℝ≥0∞)+(u : ℝ≥0∞) := add_le_add le_rfl (sInf_le huv)
      _ = (t : ℝ≥0∞) := by rw [← ENNReal.coe_add,hru]
