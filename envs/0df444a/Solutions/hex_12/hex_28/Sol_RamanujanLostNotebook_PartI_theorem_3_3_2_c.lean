-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_3_3_2_c
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T20:52:03.333937+00:00
-- url     : https://prove2.me/submissions/40d31412-d52a-405b-a9e2-d18f753ad34a

import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_5f.hex_18.Def_RamanujanLostNotebook_PartI_ch03_ch03Cubic
import Definitions.hex_70.hex_7f.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicConverges
import Definitions.hex_aa.hex_c2.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicReal
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_cd.hex_87.Def_RamanujanLostNotebook_PartI_ch03_ch03SignedRoot
import Definitions.hex_73.hex_4c.Def_RNotes_P2M_PartI_cubic_cf_theta_r3
import Theorems.hex_90.hex_a8.Thm_RamanujanLostNotebook_PartI_entry_3_3_1_a
import Definitions.hex_a3.hex_f3.Def_RNotes_P2M_PartI_cubic_cf_H_r2
import Definitions.hex_0d.hex_01.Def_RNotes_P2M_PartI_cubic_cf_dissection_r3
import Definitions.hex_0a.hex_af.Def_RNotes_P2M_PartI_entry_1_3_1_p02_aux
import Definitions.hex_c5.hex_a6.Def_RNotes_PartIII_Chapter06_EtaCubeActual
import Theorems.hex_b3.hex_14.Thm_RamanujanLostNotebook_PartI_theorem_3_3_1_b
import Definitions.hex_a3.hex_f3.Def_RNotes_P2M_PartI_cubic_cf_H_r2
import Definitions.hex_0d.hex_01.Def_RNotes_P2M_PartI_cubic_cf_dissection_r3
import Definitions.hex_0a.hex_af.Def_RNotes_P2M_PartI_entry_1_3_1_p02_aux
import Definitions.hex_c5.hex_a6.Def_RNotes_PartIII_Chapter06_EtaCubeActual
import Theorems.hex_e0.hex_93.Thm_RamanujanLostNotebook_PartI_theorem_3_3_2_a
import Definitions.hex_a3.hex_f3.Def_RNotes_P2M_PartI_cubic_cf_H_r2
import Definitions.hex_0d.hex_01.Def_RNotes_P2M_PartI_cubic_cf_dissection_r3
import Definitions.hex_0a.hex_af.Def_RNotes_P2M_PartI_entry_1_3_1_p02_aux
import Definitions.hex_c5.hex_a6.Def_RNotes_PartIII_Chapter06_EtaCubeActual
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_3_3_2_c`

Title: Cubic reciprocity c.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Theorem 3.3.2, p. 98, eq. (3.3.26).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

private lemma c_im_zero {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (ch03Cubic (s : ℂ)).im = 0 := by
  have hn : ‖(s : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]; exact hs1
  have h3 : (s : ℂ) ^ 3 = ((s ^ 3 : ℝ) : ℂ) := by push_cast; ring
  rw [ch03Cubic_eq (s : ℂ) hn, h3,
    H_eq_real_of_pos (pow_pos hs0 3) (pow_lt_one₀ hs0.le hs1 (by norm_num)),
    ← Complex.ofReal_mul, Complex.ofReal_im]

private lemma c_real_cast {q s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hroot : ch03SignedRoot q = s) :
    ch03Cubic (s : ℂ) = (ch03CubicReal q : ℂ) := by
  unfold ch03CubicReal
  rw [hroot]
  apply Complex.ext
  · simp
  · rw [Complex.ofReal_im]; exact c_im_zero hs0 hs1

private lemma c_quad {q c : ℝ} (hc : 0 < c) (hq : q = Real.exp (-c)) :
    0 < ch03CubicReal q ∧ 0 < ch03CubicReal (q ^ 2) ∧
    ch03CubicReal q ^ 2 + 2 * ch03CubicReal (q ^ 2) ^ 2 * ch03CubicReal q
      - ch03CubicReal (q ^ 2) = 0 := by
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = Real.exp (-c / 3) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have hq1 : q < 1 := by rw [hq, Real.exp_lt_one_iff]; linarith
  have hr0 : 0 < r := by rw [hrdef]; positivity
  have hr1 : r < 1 := by rw [hrdef, Real.exp_lt_one_iff]; linarith
  have hroot : ch03SignedRoot q = r := by
    rw [hq, hrdef]; exact (signed_root_exp hc).1
  have hroot2 : ch03SignedRoot (q ^ 2) = r ^ 2 := by
    have hq2 : q ^ 2 = Real.exp (-(2 * c)) := by
      rw [hq, ← Real.exp_nat_mul]; congr 1; ring
    rw [hq2, (signed_root_exp (by positivity : 0 < 2 * c)).1, hrdef, ← Real.exp_nat_mul]
    congr 1; ring
  have hrn : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]; exact hr1
  have huC := c_real_cast hr0 hr1 hroot
  have hwC : ch03Cubic ((r : ℂ) ^ 2) = (ch03CubicReal (q ^ 2) : ℂ) := by
    have h := c_real_cast (pow_pos hr0 2) (pow_lt_one₀ hr0.le hr1 (by norm_num)) hroot2
    rwa [Complex.ofReal_pow] at h
  have hb := (theorem_3_3_1_b (r : ℂ) hrn).2.2
  rw [huC, hwC] at hb
  refine ⟨(cubic_product_real_signs hq0 hq1).1,
    (cubic_product_real_signs (pow_pos hq0 2) (pow_lt_one₀ hq0.le hq1 (by norm_num))).1, ?_⟩
  exact_mod_cast hb

private lemma c_recip {γ δ q p : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (h : γ * δ = 1)
    (hq : q = Real.exp (-2 * Real.pi * γ)) (hp : p = Real.exp (-2 * Real.pi * δ)) :
    (4 * ch03CubicReal q ^ 2 + 1 / ch03CubicReal q - 3) *
      (4 * ch03CubicReal p ^ 2 + 1 / ch03CubicReal p - 3) = 27 := by
  subst hq hp
  exact (theorem_3_3_2_a γ δ hγ hδ h).2.2.2.2

private lemma c_W_of_quad {u w : ℝ} (hu : u ≠ 0) (hw : w ≠ 0)
    (hb : u ^ 2 + 2 * w ^ 2 * u - w = 0) :
    4 * w ^ 2 + 1 / w - 3 = (1 + u) ^ 2 * (1 - 2 * u) / u ^ 2 := by
  have h1 : 1 / w * w = 1 := by rw [one_div, inv_mul_cancel₀ hw]
  have hinv : 1 / w * u ^ 2 = 1 - 2 * u * w := by
    linear_combination (1 / w) * hb + (1 - 2 * u * w) * h1
  rw [eq_div_iff (pow_ne_zero 2 hu)]
  linear_combination hinv + 2 * u * hb

private lemma c_W_factor {t : ℝ} (ht : 0 < t) :
    4 * t ^ 2 + 1 / t - 3 = (1 + t) * (1 - 2 * t) ^ 2 / t := by
  have h1 : 1 / t * t = 1 := by rw [one_div, inv_mul_cancel₀ ht.ne']
  rw [eq_div_iff ht.ne']
  linear_combination h1

private lemma c_core {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (E1 : (4 * x ^ 2 + 1 / x - 3) * ((1 + y) ^ 2 * (1 - 2 * y) / y ^ 2) = 27)
    (E2 : ((1 + x) ^ 2 * (1 - 2 * x) / x ^ 2) * (4 * y ^ 2 + 1 / y - 3) = 27) :
    (1 + x) * (1 + y) = 3 / 2 := by
  rw [c_W_factor hx, div_mul_div_comm, div_eq_iff (by positivity)] at E1
  rw [c_W_factor hy, div_mul_div_comm, div_eq_iff (by positivity)] at E2
  have hE1 : ((1 - 2*x) * (1 + y)) ^ 2 * ((1 - 2*y) * (1 + x)) = 27 * x * y ^ 2 := by
    linear_combination E1
  have hE2 : ((1 - 2*y) * (1 + x)) ^ 2 * ((1 - 2*x) * (1 + y)) = 27 * x ^ 2 * y := by
    linear_combination E2
  have hQ : 0 < (1 - 2*y) * (1 + x) := by
    have h : 0 < ((1 - 2*x) * (1 + y)) ^ 2 * ((1 - 2*y) * (1 + x)) := by
      rw [hE1]; positivity
    exact pos_of_mul_pos_right h (sq_nonneg _)
  have hP : 0 < (1 - 2*x) * (1 + y) := by
    have h : 0 < ((1 - 2*y) * (1 + x)) ^ 2 * ((1 - 2*x) * (1 + y)) := by
      rw [hE2]; positivity
    exact pos_of_mul_pos_right h (sq_nonneg _)
  have hPQ : (1 - 2*x) * (1 + y) * x - (1 - 2*y) * (1 + x) * y = 0 := by
    have h0 : ((1 - 2*x) * (1 + y)) * ((1 - 2*y) * (1 + x)) *
        ((1 - 2*x) * (1 + y) * x - (1 - 2*y) * (1 + x) * y) = 0 := by
      linear_combination x * hE1 - y * hE2
    exact (mul_eq_zero.mp h0).resolve_left (mul_pos hP hQ).ne'
  have h3 : x * (((1 - 2*x) * (1 + y)) ^ 3 - 27 * y ^ 3) = 0 := by
    linear_combination y * hE1 + ((1 - 2*x) * (1 + y)) ^ 2 * hPQ
  have h4 := (mul_eq_zero.mp h3).resolve_left hx.ne'
  have h5 : ((1 - 2*x) * (1 + y) - 3 * y) *
      (((1 - 2*x) * (1 + y)) ^ 2 + 3 * y * ((1 - 2*x) * (1 + y)) + 9 * y ^ 2) = 0 := by
    linear_combination h4
  have h6 : 0 < ((1 - 2*x) * (1 + y)) ^ 2 + 3 * y * ((1 - 2*x) * (1 + y)) + 9 * y ^ 2 := by
    have := mul_pos hy hP
    have := pow_pos hy 2
    nlinarith [sq_nonneg ((1 - 2*x) * (1 + y))]
  have h7 := (mul_eq_zero.mp h5).resolve_right h6.ne'
  linear_combination (-1/2 : ℝ) * h7

private lemma c_alg {x y wx wy : ℝ} (hx : 0 < x) (hy : 0 < y) (hwx : 0 < wx) (hwy : 0 < wy)
    (qx : x ^ 2 + 2 * wx ^ 2 * x - wx = 0) (qy : y ^ 2 + 2 * wy ^ 2 * y - wy = 0)
    (E1 : (4 * x ^ 2 + 1 / x - 3) * (4 * wy ^ 2 + 1 / wy - 3) = 27)
    (E2 : (4 * wx ^ 2 + 1 / wx - 3) * (4 * y ^ 2 + 1 / y - 3) = 27) :
    (1 + x) * (1 + y) = 3 / 2 := by
  rw [c_W_of_quad hy.ne' hwy.ne' qy] at E1
  rw [c_W_of_quad hx.ne' hwx.ne' qx] at E2
  exact c_core hx hy E1 E2

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (h : α * β = 1) :
    (ch03CubicConverges ((ch03SignedRoot (Real.exp (((-(Real.sqrt 2)) * Real.pi) * α))) : ℂ)) ∧
    (ch03CubicConverges ((ch03SignedRoot (Real.exp (((-(Real.sqrt 2)) * Real.pi) * β))) : ℂ)) ∧
    ((1 + ch03CubicReal (Real.exp (-Real.sqrt 2 * Real.pi * α))) * (1 + ch03CubicReal (Real.exp (-Real.sqrt 2 * Real.pi * β))) = 3 / 2) := by
  have hrootα : ch03SignedRoot (Real.exp (((-(Real.sqrt 2)) * Real.pi) * α)) =
      Real.exp (-Real.sqrt 2 * Real.pi * α / 3) := by
    have hc : 0 < Real.sqrt 2 * Real.pi * α := by positivity
    have h := (signed_root_exp (c := Real.sqrt 2 * Real.pi * α) hc).1
    have harg : (-(Real.sqrt 2)) * Real.pi * α = -(Real.sqrt 2 * Real.pi * α) := by ring
    have hval : -(Real.sqrt 2 * Real.pi * α) / 3 = -Real.sqrt 2 * Real.pi * α / 3 := by ring
    rw [harg, h, hval]
  have hrootβ : ch03SignedRoot (Real.exp (((-(Real.sqrt 2)) * Real.pi) * β)) =
      Real.exp (-Real.sqrt 2 * Real.pi * β / 3) := by
    have hc : 0 < Real.sqrt 2 * Real.pi * β := by positivity
    have h := (signed_root_exp (c := Real.sqrt 2 * Real.pi * β) hc).1
    have harg : (-(Real.sqrt 2)) * Real.pi * β = -(Real.sqrt 2 * Real.pi * β) := by ring
    have hval : -(Real.sqrt 2 * Real.pi * β) / 3 = -Real.sqrt 2 * Real.pi * β / 3 := by ring
    rw [harg, h, hval]
  have hconvα : ch03CubicConverges ((ch03SignedRoot (Real.exp (((-(Real.sqrt 2)) * Real.pi) * α))) : ℂ) := by
    rw [hrootα]
    have hnorm : ‖(Real.exp (-Real.sqrt 2 * Real.pi * α / 3) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [Real.exp_lt_one_iff]
      have : 0 < Real.sqrt 2 * Real.pi * α / 3 := by positivity
      linarith
    exact (entry_3_3_1_a _ hnorm).1
  have hconvβ : ch03CubicConverges ((ch03SignedRoot (Real.exp (((-(Real.sqrt 2)) * Real.pi) * β))) : ℂ) := by
    rw [hrootβ]
    have hnorm : ‖(Real.exp (-Real.sqrt 2 * Real.pi * β / 3) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [Real.exp_lt_one_iff]
      have : 0 < Real.sqrt 2 * Real.pi * β / 3 := by positivity
      linarith
    exact (entry_3_3_1_a _ hnorm).1
  have hmain : (1 + ch03CubicReal (Real.exp (-Real.sqrt 2 * Real.pi * α))) *
      (1 + ch03CubicReal (Real.exp (-Real.sqrt 2 * Real.pi * β))) = 3 / 2 := by
    have hs0 : Real.sqrt 2 ≠ 0 := by positivity
    have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    obtain ⟨qa, hqa⟩ : ∃ q : ℝ, q = Real.exp (-Real.sqrt 2 * Real.pi * α) := ⟨_, rfl⟩
    obtain ⟨qb, hqb⟩ : ∃ q : ℝ, q = Real.exp (-Real.sqrt 2 * Real.pi * β) := ⟨_, rfl⟩
    rw [← hqa, ← hqb]
    have hqa1 : qa = Real.exp (-(Real.sqrt 2 * Real.pi * α)) := by rw [hqa]; congr 1; ring
    have hqb1 : qb = Real.exp (-(Real.sqrt 2 * Real.pi * β)) := by rw [hqb]; congr 1; ring
    have hqa2 : qa = Real.exp (-2 * Real.pi * (α / Real.sqrt 2)) := by
      rw [hqa]; congr 1
      rw [mul_div_assoc', eq_div_iff hs0]
      linear_combination (-(Real.pi * α)) * hs2
    have hqb2 : qb = Real.exp (-2 * Real.pi * (β / Real.sqrt 2)) := by
      rw [hqb]; congr 1
      rw [mul_div_assoc', eq_div_iff hs0]
      linear_combination (-(Real.pi * β)) * hs2
    have hqa3 : qa ^ 2 = Real.exp (-2 * Real.pi * (Real.sqrt 2 * α)) := by
      rw [hqa, ← Real.exp_nat_mul]; congr 1; ring
    have hqb3 : qb ^ 2 = Real.exp (-2 * Real.pi * (Real.sqrt 2 * β)) := by
      rw [hqb, ← Real.exp_nat_mul]; congr 1; ring
    have hγδ1 : α / Real.sqrt 2 * (Real.sqrt 2 * β) = 1 := by
      rw [div_mul_eq_mul_div, div_eq_iff hs0]; linear_combination Real.sqrt 2 * h
    have hγδ2 : Real.sqrt 2 * α * (β / Real.sqrt 2) = 1 := by
      rw [mul_div_assoc', div_eq_iff hs0]; linear_combination Real.sqrt 2 * h
    have hE1 := c_recip (by positivity) (by positivity) hγδ1 hqa2 hqb3
    have hE2 := c_recip (by positivity) (by positivity) hγδ2 hqa3 hqb2
    obtain ⟨hua, hwa, hqa_q⟩ := c_quad (by positivity : 0 < Real.sqrt 2 * Real.pi * α) hqa1
    obtain ⟨hub, hwb, hqb_q⟩ := c_quad (by positivity : 0 < Real.sqrt 2 * Real.pi * β) hqb1
    exact c_alg hua hub hwa hwb hqa_q hqb_q hE1 hE2
  exact ⟨hconvα, hconvβ, hmain⟩
