-- Prove2me | Definitions.hex_87.hex_a8.Def_MTightCornerPhaseRounding
-- name    : MTightCornerPhaseRounding
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T20:38:26.873039+00:00
-- url     : https://prove2.me/theorems/87a85f2c-3c5d-5aee-81e3-f4b7a4e9e5d6
-- title:
--   Matroid prophet module Submission.TightCorner.PhaseRounding
-- statement:
--   Module `Submission.TightCorner.PhaseRounding` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/PhaseRounding.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_b1.hex_9d.Def_MOAIProbabilityMatroidProphetRounding
import Mathlib.Algebra.Field.GeomSum
import Definitions.hex_7d.hex_79.Def_MTightCornerPhaseIndex

/-! The phase average in Chen §8.  The optimum is bounded using the *same*
independent set at all phases. No bound on the weight range is needed. -/

namespace TightCorner
open scoped BigOperators
open OAI.MatroidProphet

noncomputable def phaseRound (θ : ℝ) (L q : ℕ) (x : ℝ) : ℝ :=
  θ ^ q * roundedWeight (θ ^ L) (x / θ ^ q)

private theorem roundedWeight_interval {b y : ℝ} (hb : 1 < b) (hy : 0 < y)
    (j : ℤ) (hl : b ^ j ≤ y) (hu : y < b ^ (j + 1)) : roundedWeight b y = b ^ j := by
  have hf : ⌊Real.logb b y⌋ = j := Int.floor_eq_iff.mpr ⟨
    (Real.le_logb_iff_rpow_le hb hy).2 (by simpa only [Real.rpow_intCast] using hl),
    (Real.logb_lt_iff_lt_rpow hb hy).2 (by
      rw [show (j : ℝ) + 1 = ((j + 1 : ℤ) : ℝ) by simp only [Int.cast_add, Int.cast_one],
        Real.rpow_intCast]
      exact hu)⟩
  simp only [roundedWeight, roundedLevel, if_pos hy, hf, levelWeight]

private theorem phaseRound_eq_zpow {θ x : ℝ} (hθ : 1 < θ) (hx : 0 < x)
    {L : ℕ} (hL : 0 < L) (q : Fin L) :
    phaseRound θ L q.val x = θ ^ (⌊Real.logb θ x⌋ - ((phaseRem hL ⌊Real.logb θ x⌋ q).val : ℤ)) := by
  let k : ℤ := ⌊Real.logb θ x⌋
  let r : ℤ := ((phaseRem hL k q).val : ℤ)
  let j : ℤ := (k - (q.val : ℤ)) / (L : ℤ)
  have hr₀ : 0 ≤ r := Int.natCast_nonneg _
  have hr₁ : r < (L : ℤ) := by
    change ((phaseRem hL k q).val : ℤ) < (L : ℤ)
    exact_mod_cast (phaseRem hL k q).isLt
  have he : k - r = (q.val : ℤ) + (L : ℤ) * j := phaseRem_decompose hL k q
  have he' : (q.val : ℤ) + (L : ℤ) * (j + 1) = k - r + (L : ℤ) := by
    rw [mul_add, mul_one, ← add_assoc, ← he]
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hB : 1 < θ ^ L := one_lt_pow₀ hθ hL.ne'
  have hq : 0 < θ ^ q.val := pow_pos hθ0 _
  have scale (z : ℤ) : θ ^ ((q.val : ℤ) + (L : ℤ) * z) = θ ^ q.val * (θ ^ L) ^ z := by
    rw [zpow_add₀ hθ0.ne', zpow_mul, zpow_natCast, zpow_natCast]
  have hxl : θ ^ k ≤ x := by
    rw [← Real.rpow_intCast]
    exact (Real.le_logb_iff_rpow_le hθ hx).1 (Int.floor_le _)
  have hxu : x < θ ^ (k + 1) := by
    rw [← Real.rpow_intCast, Int.cast_add, Int.cast_one]
    exact (Real.logb_lt_iff_lt_rpow hθ hx).1 (Int.lt_floor_add_one _)
  have hl : (θ ^ L) ^ j ≤ x / θ ^ q.val := by
    apply (le_div_iff₀ hq).2
    rw [mul_comm, ← scale, ← he]
    exact (zpow_le_zpow_right₀ hθ.le (by omega : k - r ≤ k)).trans hxl
  have hu : x / θ ^ q.val < (θ ^ L) ^ (j + 1) := by
    apply (div_lt_iff₀ hq).2
    rw [mul_comm ((θ ^ L) ^ (j + 1)), ← scale, he']
    exact hxu.trans_le (zpow_le_zpow_right₀ hθ.le (by omega : k + 1 ≤ k - r + (L : ℤ)))
  change θ ^ q.val * roundedWeight (θ ^ L) (x / θ ^ q.val) = θ ^ (k - r)
  rw [roundedWeight_interval hB (div_pos hx hq) j hl hu, ← scale, ← he]

theorem phaseRound_nonneg {θ : ℝ} (hθ : 0 < θ) (L q : ℕ) (x : ℝ) :
    0 ≤ phaseRound θ L q x :=
  mul_nonneg (pow_pos hθ q).le (roundedWeight_nonneg (pow_pos hθ L) _)

theorem phaseRound_mono {θ : ℝ} (hθ : 1 < θ) {L : ℕ} (hL : 0 < L) (q : ℕ)
    {x y : ℝ} (hxy : x ≤ y) : phaseRound θ L q x ≤ phaseRound θ L q y := by
  have h0 : 0 < θ := zero_lt_one.trans hθ
  have hq : 0 < θ ^ q := pow_pos h0 _
  have hb : 1 < θ ^ L := one_lt_pow₀ hθ hL.ne'
  unfold phaseRound
  apply mul_le_mul_of_nonneg_left _ hq.le
  have hd := div_le_div_of_nonneg_right hxy hq.le
  by_cases hx : 0 < x / θ ^ q
  · have hy := hx.trans_le hd
    simp only [roundedWeight, roundedLevel, if_pos hx, if_pos hy, levelWeight]
    exact zpow_le_zpow_right₀ hb.le (Int.floor_mono (Real.logb_le_logb_of_le hb hx hd))
  · simpa only [roundedWeight, roundedLevel, if_neg hx, levelWeight] using
      (roundedWeight_nonneg (pow_pos h0 L) (y / θ ^ q))

private theorem phaseFactor_nonneg {θ : ℝ} (hθ : 1 < θ) {L : ℕ} (hL : 0 < L) :
    0 ≤ (1 - (θ ^ L)⁻¹) / (θ - 1) := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  exact div_nonneg (sub_nonneg.mpr ((inv_le_one₀ (pow_pos hθ0 L)).2
    (one_lt_pow₀ hθ hL.ne').le)) (sub_pos.mpr hθ).le

/-- Sum, not average, of phase-rounded weights. The power immediately above the
finest-grid floor gives the factor uniform in `x`, even at grid boundaries. -/
theorem phaseRound_sum_lower {θ : ℝ} (hθ : 1 < θ) {L : ℕ} (hL : 0 < L)
    {x : ℝ} (hx : 0 ≤ x) :
    ((1 - (θ ^ L)⁻¹) / (θ - 1)) * x ≤ ∑ q : Fin L, phaseRound θ L q.val x := by
  rcases hx.eq_or_lt with h | h
  · simp [← h, phaseRound, roundedWeight, roundedLevel, levelWeight]
  let k : ℤ := ⌊Real.logb θ x⌋
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hsum : (∑ q : Fin L, phaseRound θ L q.val x) =
      θ ^ k * ∑ r : Fin L, θ⁻¹ ^ r.val := by
    have hperm : Function.Involutive (phaseRem hL k) := phaseRem_involutive hL k
    rw [Finset.mul_sum, ← hperm.bijective.sum_comp (fun r : Fin L => θ ^ k * θ⁻¹ ^ r.val)]
    apply Finset.sum_congr rfl
    intro q _
    rw [phaseRound_eq_zpow hθ h hL, zpow_sub₀ hθ0.ne', zpow_natCast, inv_pow, div_eq_mul_inv]
  have htop : x ≤ θ ^ k * θ := by
    rw [← zpow_add_one₀ hθ0.ne', ← Real.rpow_intCast, Int.cast_add, Int.cast_one]
    exact ((Real.logb_lt_iff_lt_rpow hθ h).1 (Int.lt_floor_add_one _)).le
  calc
    _ ≤ ((1 - (θ ^ L)⁻¹) / (θ - 1)) * (θ ^ k * θ) :=
      mul_le_mul_of_nonneg_left htop (phaseFactor_nonneg hθ hL)
    _ = ∑ q : Fin L, phaseRound θ L q.val x := by
      rw [hsum, Fin.sum_univ_eq_sum_range, geom_sum_inv hθ.ne' hθ0.ne', inv_pow, div_eq_mul_inv]
      ring

/-- The same geometric sum also bounds the average size of the coarse-grid
maximum by the maximum on the fine grid. No loss on the fine grid is charged. -/
theorem phaseRound_sum_upper_fine {θ : ℝ} (hθ : 1 < θ) {L : ℕ} (hL : 0 < L)
    {x : ℝ} (hx : 0 ≤ x) :
    (∑ q : Fin L, phaseRound θ L q.val x) ≤ θ / (θ - 1) * roundedWeight θ x := by
  rcases hx.eq_or_lt with h | h
  · simp [← h, phaseRound, roundedWeight, roundedLevel, levelWeight]
  let k : ℤ := ⌊Real.logb θ x⌋
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hsum : (∑ q : Fin L, phaseRound θ L q.val x) =
      θ ^ k * ∑ r : Fin L, θ⁻¹ ^ r.val := by
    have hperm : Function.Involutive (phaseRem hL k) := phaseRem_involutive hL k
    rw [Finset.mul_sum, ← hperm.bijective.sum_comp (fun r : Fin L => θ ^ k * θ⁻¹ ^ r.val)]
    apply Finset.sum_congr rfl
    intro q _
    rw [phaseRound_eq_zpow hθ h hL, zpow_sub₀ hθ0.ne', zpow_natCast, inv_pow, div_eq_mul_inv]
  calc
    _ = θ / (θ - 1) * ((1 - (θ ^ L)⁻¹) * θ ^ k) := by
      rw [hsum, Fin.sum_univ_eq_sum_range, geom_sum_inv hθ.ne' hθ0.ne', inv_pow, div_eq_mul_inv]
      ring
    _ ≤ θ / (θ - 1) * θ ^ k := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hθ0.le (sub_nonneg.mpr hθ.le))
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (sub_le_self 1 (inv_nonneg.mpr (pow_nonneg hθ0.le L))) (zpow_pos hθ0 k).le
    _ = _ := by simp only [roundedWeight, roundedLevel, if_pos h, levelWeight, k]

/-- Weighted version: discounting phases by total weight `E` loses at most `E * x`,
since every phase-rounded value is at most `x`. -/
theorem phaseRound_weighted_sum_lower {θ : ℝ} (hθ : 1 < θ) {L : ℕ} (hL : 0 < L)
    {x : ℝ} (hx : 0 ≤ x) (a : Fin L → ℝ) (ha0 : ∀ q, 0 ≤ a q) (ha1 : ∀ q, a q ≤ 1)
    (E : ℝ) (hE : (∑ q, (1 - a q)) ≤ E) :
    (((1 - (θ ^ L)⁻¹) / (θ - 1)) - E) * x ≤ ∑ q : Fin L, a q * phaseRound θ L q.val x := by
  have hle : ∀ q : Fin L, phaseRound θ L q.val x ≤ x := by
    intro q
    unfold phaseRound
    have h1 := roundedWeight_le (one_lt_pow₀ hθ hL.ne') (x := x / θ ^ q.val)
      (div_nonneg hx (pow_pos (zero_lt_one.trans hθ) _).le)
    have h2 : θ ^ q.val * roundedWeight (θ ^ L) (x / θ ^ q.val) ≤
        θ ^ q.val * (x / θ ^ q.val) :=
      mul_le_mul_of_nonneg_left h1 (pow_pos (zero_lt_one.trans hθ) _).le
    rwa [mul_div_cancel₀ _ (pow_pos (zero_lt_one.trans hθ) _).ne'] at h2
  have hloss : (∑ q, (1 - a q) * phaseRound θ L q.val x) ≤ E * x := by
    calc (∑ q, (1 - a q) * phaseRound θ L q.val x)
        ≤ ∑ q, (1 - a q) * x := by
          apply Finset.sum_le_sum
          intro q _
          exact mul_le_mul_of_nonneg_left (hle q) (sub_nonneg.mpr (ha1 q))
      _ = (∑ q, (1 - a q)) * x := by rw [Finset.sum_mul]
      _ ≤ E * x := mul_le_mul_of_nonneg_right hE hx
  have hdecomp : (∑ q : Fin L, phaseRound θ L q.val x) =
      (∑ q, a q * phaseRound θ L q.val x) + ∑ q, (1 - a q) * phaseRound θ L q.val x := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    ring
  have hmain := phaseRound_sum_lower hθ hL hx
  rw [hdecomp] at hmain
  linarith

/-- The summed phase estimate passes to the matroid optimum. -/
theorem phaseOptimum_sum_lower {n : ℕ} (M : Matroid (Fin n)) (w : Weights n)
    (hw : ∀ e, 0 ≤ w e) {θ : ℝ} (hθ : 1 < θ) {L : ℕ} (hL : 0 < L) :
    ((1 - (θ ^ L)⁻¹) / (θ - 1)) * optimum M w ≤
      ∑ q : Fin L, optimum M (fun e => phaseRound θ L q.val (w e)) := by
  classical
  have hopt : ∃ I : Finset (Fin n), M.Indep (I : Set (Fin n)) ∧
      optimum M w = ∑ e ∈ I, w e := by
    obtain ⟨I, _, hI⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun I : Finset (Fin n) => if M.Indep (I : Set (Fin n)) then ∑ e ∈ I, w e else 0)
    by_cases hi : M.Indep (I : Set (Fin n))
    · exact ⟨I, hi, by simpa only [optimum, if_pos hi] using hI⟩
    · refine ⟨∅, by simpa using M.empty_indep, ?_⟩
      simpa only [optimum, if_neg hi, Finset.sum_empty] using hI
  obtain ⟨I, hI, hopt⟩ := hopt
  calc
    _ = ∑ e ∈ I, ((1 - (θ ^ L)⁻¹) / (θ - 1)) * w e := by
      rw [hopt, Finset.mul_sum]
    _ ≤ ∑ e ∈ I, ∑ q : Fin L, phaseRound θ L q.val (w e) :=
      Finset.sum_le_sum (fun e _ => phaseRound_sum_lower hθ hL (hw e))
    _ = ∑ q : Fin L, ∑ e ∈ I, phaseRound θ L q.val (w e) := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum (fun q _ => sum_le_optimum M _ I hI)

/-- Weighted summed phase estimate passes to the matroid optimum. -/
theorem phaseOptimum_weighted_sum_lower {n : ℕ} (M : Matroid (Fin n)) (w : Weights n)
    (hw : ∀ e, 0 ≤ w e) {θ : ℝ} (hθ : 1 < θ) {L : ℕ} (hL : 0 < L)
    (a : Fin L → ℝ) (ha0 : ∀ q, 0 ≤ a q) (ha1 : ∀ q, a q ≤ 1)
    (E : ℝ) (hE : (∑ q, (1 - a q)) ≤ E) :
    (((1 - (θ ^ L)⁻¹) / (θ - 1)) - E) * optimum M w ≤
      ∑ q : Fin L, a q * optimum M (fun e => phaseRound θ L q.val (w e)) := by
  classical
  have hopt : ∃ I : Finset (Fin n), M.Indep (I : Set (Fin n)) ∧
      optimum M w = ∑ e ∈ I, w e := by
    obtain ⟨I, _, hI⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun I : Finset (Fin n) => if M.Indep (I : Set (Fin n)) then ∑ e ∈ I, w e else 0)
    by_cases hi : M.Indep (I : Set (Fin n))
    · exact ⟨I, hi, by simpa only [optimum, if_pos hi] using hI⟩
    · refine ⟨∅, by simpa using M.empty_indep, ?_⟩
      simpa only [optimum, if_neg hi, Finset.sum_empty] using hI
  obtain ⟨I, hI, hopt⟩ := hopt
  calc
    _ = ∑ e ∈ I, (((1 - (θ ^ L)⁻¹) / (θ - 1)) - E) * w e := by
      rw [hopt, Finset.mul_sum]
    _ ≤ ∑ e ∈ I, ∑ q : Fin L, a q * phaseRound θ L q.val (w e) :=
      Finset.sum_le_sum (fun e _ => phaseRound_weighted_sum_lower hθ hL (hw e) a ha0 ha1 E hE)
    _ = ∑ q : Fin L, a q * (∑ e ∈ I, phaseRound θ L q.val (w e)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.mul_sum]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro q _
      exact mul_le_mul_of_nonneg_left (sum_le_optimum M _ I hI) (ha0 q)

/-- Convert a uniform per-phase fixed-vector guarantee into a guarantee against
unrounded optimum. `g` can be the phase-conditioned expected worst-order reward. -/
theorem phasePayoff_average_lower {n : ℕ} (M : Matroid (Fin n)) (w : Weights n)
    (hw : ∀ e, 0 ≤ w e) {θ : ℝ} (hθ : 1 < θ) {L : ℕ} (hL : 0 < L)
    {a : ℝ} (ha : 0 ≤ a) (g : Fin L → ℝ)
    (hg : ∀ q, a * optimum M (fun e => phaseRound θ L q.val (w e)) ≤ g q) :
    (a * (1 - (θ ^ L)⁻¹) / ((L : ℝ) * (θ - 1))) * optimum M w ≤
      (∑ q : Fin L, g q) / (L : ℝ) := by
  have hLr : 0 < (L : ℝ) := by exact_mod_cast hL
  apply (le_div_iff₀ hLr).2
  calc
    _ = a * (((1 - (θ ^ L)⁻¹) / (θ - 1)) * optimum M w) := by
      field_simp [hLr.ne', sub_ne_zero.mpr hθ.ne'] <;> ring
    _ ≤ a * (∑ q : Fin L, optimum M (fun e => phaseRound θ L q.val (w e))) :=
      mul_le_mul_of_nonneg_left (phaseOptimum_sum_lower M w hw hθ hL) ha
    _ ≤ ∑ q : Fin L, g q := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun q _ => hg q)

end TightCorner


