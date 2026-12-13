-- Prove2me | solution 1 for ApproxQCA1D.proposition_A_7
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-13T01:20:03.621545+00:00
-- url     : https://prove2.me/submissions/849f2dc8-0011-4a69-bc12-b9ec54e2b13a

import Mathlib

theorem solution {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [FiniteDimensional ℂ B] (x : B) (ε : ℝ) (hx : ‖star x * x - 1‖ ≤ ε) (hε : ε < 1 / 2) :
    IsUnit (star x * x) ∧
      x * (star x * x) ^ (-(1 / 2 : ℝ)) ∈ unitary B ∧
      ‖x - x * (star x * x) ^ (-(1 / 2 : ℝ))‖ ≤ 2 * ε := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hx
  rcases subsingleton_or_nontrivial B with hB | hB
  · refine ⟨isUnit_of_subsingleton _, ?_, ?_⟩
    · rw [Unitary.mem_iff]; exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    · rw [Subsingleton.elim (x - x * (star x * x) ^ (-(1 / 2 : ℝ))) 0, norm_zero]; linarith
  set a := star x * x with ha_def
  have ha : 0 ≤ a := star_mul_self_nonneg x
  have hu : IsUnit a := by
    have h1 : ‖1 - a‖ < 1 := by rw [norm_sub_rev]; linarith
    have := isUnit_one_sub_of_norm_lt_one h1
    simpa using this
  have hsp : IsStrictlyPositive a := hu.isStrictlyPositive ha
  set r := a ^ (-(1 / 2 : ℝ)) with hr
  set s := a ^ (1 / 2 : ℝ) with hs
  have hrs : star r = r := (CFC.rpow_nonneg (a := a) (y := -(1 / 2 : ℝ))).isSelfAdjoint
  have h1 : r * s = 1 := CFC.rpow_neg_mul_rpow (1 / 2 : ℝ) hsp
  have h2 : s * r = 1 := CFC.rpow_mul_rpow_neg (1 / 2 : ℝ) hsp
  have h3 : r * a = s := by
    conv_lhs => rw [← CFC.rpow_one a ha]
    rw [hr, hs, ← CFC.rpow_add hu]; norm_num
  have hU1 : star (x * r) * (x * r) = 1 := by
    rw [star_mul, hrs]
    calc r * star x * (x * r) = r * a * r := by rw [ha_def]; simp only [mul_assoc]
      _ = 1 := by rw [h3, h2]
  have : IsArtinianRing B := IsArtinianRing.of_finite ℂ B
  have hU2 : (x * r) * star (x * r) = 1 := mul_eq_one_comm.1 hU1
  have hU : x * r ∈ unitary B := Unitary.mem_iff.2 ⟨hU1, hU2⟩
  refine ⟨hu, hU, ?_⟩
  have e1 : x - x * r = (x * r) * (s - 1) := by
    rw [mul_sub, mul_one, mul_assoc, h1, mul_one]
  rw [e1, CStarRing.norm_mem_unitary_mul _ hU]
  have hcont : Continuous (fun t : ℝ => t ^ (1 / 2 : ℝ)) :=
    Real.continuous_rpow_const (by norm_num)
  have e2 : s - 1 = cfc (fun t : ℝ => t ^ (1 / 2 : ℝ) - 1) a := by
    rw [cfc_sub (fun t : ℝ => t ^ (1 / 2 : ℝ)) (fun _ => (1 : ℝ)) a hcont.continuousOn,
      cfc_const_one ℝ a, hs, CFC.rpow_eq_cfc_real ha]
  rw [e2]
  have hle : ‖cfc (fun t : ℝ => t ^ (1 / 2 : ℝ) - 1) a‖ ≤ ε := by
    apply norm_cfc_le hε0
    intro t ht
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg ha ht
    have ht1 : t - 1 ∈ spectrum ℝ (a - 1) := by
      rw [spectrum.mem_iff] at ht ⊢
      convert ht using 2
      simp [map_sub]
    have hb : ‖t - 1‖ ≤ ε := (spectrum.norm_le_norm_of_mem ht1).trans hx
    rw [Real.norm_eq_abs, abs_le] at hb
    rw [← Real.sqrt_eq_rpow, Real.norm_eq_abs, abs_le]
    have hw0 := Real.sqrt_nonneg t
    have hw2 := Real.sq_sqrt ht0
    set w := Real.sqrt t
    rcases le_total w 1 with h | h
    · constructor <;> nlinarith
    · constructor <;> nlinarith
  linarith
