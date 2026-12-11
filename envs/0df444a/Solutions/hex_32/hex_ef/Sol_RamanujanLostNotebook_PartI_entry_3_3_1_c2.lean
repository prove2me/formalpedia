-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_3_3_1_c2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-11T15:42:10.523002+00:00
-- url     : https://prove2.me/submissions/3829ed29-d11e-49f2-89f9-af982e79ebf3

import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_5f.hex_18.Def_RamanujanLostNotebook_PartI_ch03_ch03Cubic
import Definitions.hex_70.hex_7f.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicConverges
import Definitions.hex_aa.hex_c2.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicReal
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_cd.hex_87.Def_RamanujanLostNotebook_PartI_ch03_ch03SignedRoot
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_e5.hex_d0.Def_RNotes_P2M_PartI_entry_3_3_1_c2_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_3_3_1_c2`

Title: Cubic radical identity c2.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.3.1, p. 94.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

set_option maxHeartbeats 2000000

/-- `thetaPhi` takes real values at real arguments. -/
private lemma e331c2_thetaPhi_real (x : ℝ) :
    thetaPhi (x : ℂ) = ((thetaPhi (x : ℂ)).re : ℂ) := by
  have h : thetaPhi (x : ℂ) =
      ((∑' n : ℤ, (x ^ (n.natAbs ^ 2)) : ℝ) : ℂ) := by
    simp only [thetaPhi, Complex.ofReal_tsum, Complex.ofReal_pow]
  rw [h, Complex.ofReal_re]

/-- Summability of the `thetaPhi` summand. -/
private lemma e331c2_summable_thetaPhi (x : ℂ) (hx0 : x ≠ 0) (hx : ‖x‖ < 1) :
    Summable (fun j : ℤ => x ^ (j.natAbs ^ 2)) := by
  have h := phi_summable hx0 hx
  refine h.congr ?_
  intro j
  have hcast : (j^2 : ℤ) = ((j.natAbs ^ 2 : ℕ) : ℤ) := by
    rw [pow_two, pow_two]
    push_cast
    rw [← pow_two, ← pow_two, sq_abs]
  rw [hcast, zpow_natCast]

/-- `φ(-y) ≠ 0` for `‖y‖ < 1`, `y ≠ 0`. -/
private lemma e331c2_phi_ne (y : ℂ) (hy : ‖y‖ < 1) (hy0 : y ≠ 0) : phi (-y) ≠ 0 := by
  rw [phi_eq_theta (-y) (neg_ne_zero.mpr hy0)]
  have hjtp := p71_jtpNeg y hy0 hy 1 1 (by norm_num)
  rw [show y^1 = y by ring, show y^(1+1) = y^2 by norm_num] at hjtp
  rw [hjtp]
  have hy2 : ‖y^2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg y) hy (by norm_num)
  exact mul_ne_zero (mul_ne_zero (b331_qpi_ne_zero y (y^2) hy hy2)
    (b331_qpi_ne_zero y (y^2) hy hy2)) (b331_qpi_ne_zero (y^2) (y^2) hy2 hy2)

/-- `thetaPhi (-y) ≠ 0` for `‖y‖ < 1`, `y ≠ 0`. -/
private lemma e331c2_thetaPhi_ne (y : ℂ) (hy : ‖y‖ < 1) (hy0 : y ≠ 0) : thetaPhi (-y) ≠ 0 := by
  have h : thetaPhi (-y) = phi (-y) :=
    (p71_thetaPhi_eq (-y)).trans (phi_eq_theta (-y) (neg_ne_zero.mpr hy0)).symm
  rw [h]
  exact e331c2_phi_ne y hy hy0

/-- The cubic continued fraction is real at a real point of `(0,1)`. -/
private lemma e331c2_ch03Cubic_im_zero {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (ch03Cubic (s : ℂ)).im = 0 := by
  have hn : ‖(s : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
    exact hs1
  have h3 : (s : ℂ) ^ 3 = ((s ^ 3 : ℝ) : ℂ) := by push_cast; ring
  rw [ch03Cubic_eq (s : ℂ) hn, h3,
    H_eq_real_of_pos (pow_pos hs0 3) (pow_lt_one₀ hs0.le hs1 (by norm_num)),
    ← Complex.ofReal_mul, Complex.ofReal_im]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
set_option maxHeartbeats 2000000
theorem solution (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    (ch03CubicConverges ((ch03SignedRoot q) : ℂ)) ∧
    ((((thetaPhi (-((q : ℂ) ^ 3)))).re ^ 4) ≠ 0) ∧
    (Summable (fun j : ℤ => (-(q : ℂ)) ^ (j.natAbs ^ 2))) ∧
    (Summable (fun j : ℤ => (-((q : ℂ) ^ 3)) ^ (j.natAbs ^ 2))) ∧
    (2 * ch03CubicReal q = Real.rpow (1 - (thetaPhi (-(q : ℂ))).re ^ 4 / (thetaPhi (-((q : ℂ) ^ 3))).re ^ 4) (1 / 3 : ℝ)) := by
  set r : ℝ := ch03SignedRoot q with hrdef
  have hr0 : 0 < r := by
    rw [hrdef, signed_root_pos hq]
    exact Real.rpow_pos_of_pos hq _
  have hr1 : r < 1 := by
    rw [hrdef, signed_root_pos hq]
    have h := Real.rpow_lt_rpow hq.le hq1 (by norm_num : (0:ℝ) < 1/3)
    simpa using h
  have hcube : r^3 = q := by
    rw [hrdef, signed_root_pos hq]
    have h := Real.rpow_inv_natCast_pow (x := q) (n := 3) hq.le (by norm_num)
    simpa [one_div] using h
  have hrnorm : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    exact hr1
  have hr0c : (r : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt hr0
  have hq_ne_c : (q : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt hq
  have hu : ch03Cubic (r : ℂ) = (ch03CubicReal q : ℂ) := by
    unfold ch03CubicReal
    rw [hrdef]
    apply Complex.ext
    · simp
    · rw [Complex.ofReal_im]
      exact e331c2_ch03Cubic_im_zero hr0 hr1
  have hconv : ch03CubicConverges ((ch03SignedRoot q) : ℂ) := by
    rw [← hrdef]
    exact (entry_3_3_1_a (r : ℂ) hrnorm).1
  have hSum1 : Summable (fun j : ℤ => (-(q : ℂ)) ^ (j.natAbs ^ 2)) :=
    e331c2_summable_thetaPhi (-(q : ℂ)) (neg_ne_zero.mpr hq_ne_c) (by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]; exact hq1)
  have hSum2 : Summable (fun j : ℤ => (-((q : ℂ) ^ 3)) ^ (j.natAbs ^ 2)) :=
    e331c2_summable_thetaPhi (-((q : ℂ) ^ 3)) (neg_ne_zero.mpr (pow_ne_zero 3 hq_ne_c)) (by
      rw [norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
      exact pow_lt_one₀ hq.le hq1 (by norm_num))
  have hB_ne : (thetaPhi (-((q : ℂ) ^ 3))).re ≠ 0 := by
    have hne : thetaPhi (-((q : ℂ) ^ 3)) ≠ 0 :=
      e331c2_thetaPhi_ne ((q : ℂ) ^ 3) (by
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
        exact pow_lt_one₀ hq.le hq1 (by norm_num)) (pow_ne_zero 3 hq_ne_c)
    intro h
    have hreal : thetaPhi (-((q : ℂ) ^ 3)) = ((thetaPhi (-((q : ℂ) ^ 3))).re : ℂ) := by
      have harg : -((q : ℂ) ^ 3) = ((-((q : ℝ) ^ 3) : ℝ) : ℂ) := by push_cast; ring
      simpa only [harg] using e331c2_thetaPhi_real (-((q : ℝ) ^ 3))
    rw [hreal, h] at hne
    exact hne rfl
  -- The key identity at `r`: `(1 - 8 G(r)^3) φ(-r^9)^4 = φ(-r^3)^4`.
  have hL1 := e331c2_hL (r : ℂ) hrnorm hr0c
  have hq3c : ((r : ℂ) ^ 3) = (q : ℂ) := by
    calc
      ((r : ℂ) ^ 3) = ((r ^ 3 : ℝ) : ℂ) := by push_cast; ring
      _ = (q : ℂ) := by rw [hcube]
  have hq9c : ((r : ℂ) ^ 9) = ((q : ℂ) ^ 3) := by
    have h9 : r ^ 9 = (q : ℝ) ^ 3 := by
      rw [show r^9 = (r^3)^3 by ring, hcube]
    calc
      ((r : ℂ) ^ 9) = ((r ^ 9 : ℝ) : ℂ) := by push_cast; ring
      _ = (((q : ℝ) ^ 3 : ℝ) : ℂ) := by rw [h9]
      _ = ((q : ℂ) ^ 3) := by push_cast; ring
  rw [hq9c, hq3c, hu] at hL1
  have hphi_q : phi (-(q : ℂ)) = ((thetaPhi (-(q : ℂ))).re : ℂ) := by
    have h1 : phi (-(q : ℂ)) = thetaPhi (-(q : ℂ)) :=
      (phi_eq_theta (-(q : ℂ)) (neg_ne_zero.mpr hq_ne_c)).trans (p71_thetaPhi_eq (-(q : ℂ))).symm
    have h2 : thetaPhi (-(q : ℂ)) = ((thetaPhi (-(q : ℂ))).re : ℂ) := by
      have harg : -(q : ℂ) = ((-(q : ℝ) : ℝ) : ℂ) := by push_cast; ring
      simpa only [harg] using e331c2_thetaPhi_real (-(q : ℝ))
    exact h1.trans h2
  have hphi_q3 : phi (-((q : ℂ) ^ 3)) = ((thetaPhi (-((q : ℂ) ^ 3))).re : ℂ) := by
    have h1 : phi (-((q : ℂ) ^ 3)) = thetaPhi (-((q : ℂ) ^ 3)) :=
      (phi_eq_theta (-((q : ℂ) ^ 3)) (neg_ne_zero.mpr (pow_ne_zero 3 hq_ne_c))).trans
        (p71_thetaPhi_eq (-((q : ℂ) ^ 3))).symm
    have h2 : thetaPhi (-((q : ℂ) ^ 3)) = ((thetaPhi (-((q : ℂ) ^ 3))).re : ℂ) := by
      have harg : -((q : ℂ) ^ 3) = ((-((q : ℝ) ^ 3) : ℝ) : ℂ) := by push_cast; ring
      simpa only [harg] using e331c2_thetaPhi_real (-((q : ℝ) ^ 3))
    exact h1.trans h2
  rw [hphi_q, hphi_q3] at hL1
  have hL1_real_mul : (1 - 8 * (ch03CubicReal q)^3) * (thetaPhi (-((q : ℂ) ^ 3))).re^4 =
      (thetaPhi (-(q : ℂ))).re^4 := by
    apply Complex.ofReal_inj.mp
    push_cast
    exact hL1
  have hL1_real : 1 - 8 * (ch03CubicReal q)^3 =
      (thetaPhi (-(q : ℂ))).re^4 / (thetaPhi (-((q : ℂ) ^ 3))).re^4 := by
    rw [eq_div_iff (pow_ne_zero 4 hB_ne)]
    exact hL1_real_mul
  have hu_pos : 0 < ch03CubicReal q := (cubic_product_real_signs hq hq1).1
  have hmain : 2 * ch03CubicReal q =
      Real.rpow (1 - (thetaPhi (-(q : ℂ))).re^4 / (thetaPhi (-((q : ℂ) ^ 3))).re^4) (1/3 : ℝ) := by
    have h8 : 1 - (thetaPhi (-(q : ℂ))).re^4 / (thetaPhi (-((q : ℂ) ^ 3))).re^4 =
        8 * (ch03CubicReal q)^3 := by linarith
    rw [h8]
    have hcube_eq : ((8 * (ch03CubicReal q)^3) ^ ((3:ℝ)⁻¹))^3 =
        (2 * ch03CubicReal q)^3 := by
      have h := Real.rpow_inv_natCast_pow (x := 8 * (ch03CubicReal q)^3) (n := 3)
        (by positivity) (by norm_num)
      rw [show ((3:ℝ)⁻¹) = (((3:ℕ):ℝ)⁻¹) by norm_num]
      rw [h]
      ring
    have h1 : 0 ≤ (8 * (ch03CubicReal q)^3) ^ ((3:ℝ)⁻¹) :=
      Real.rpow_nonneg (by positivity) _
    have h2 : 0 ≤ 2 * ch03CubicReal q := by positivity
    have heq : (8 * (ch03CubicReal q)^3) ^ ((3:ℝ)⁻¹) = 2 * ch03CubicReal q :=
      (pow_left_inj₀ h1 h2 (by norm_num : (3:ℕ) ≠ 0)).mp hcube_eq
    simpa [one_div] using heq.symm
  exact ⟨hconv, pow_ne_zero 4 hB_ne, hSum1, hSum2, hmain⟩
