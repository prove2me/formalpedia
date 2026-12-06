-- Prove2me | Definitions.hex_8f.hex_61.Def_RNotes_Upstream_EtaSL2Transform
-- name    : RNotes_Upstream_EtaSL2Transform
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T19:42:09.808409+00:00
-- url     : https://prove2.me/theorems/8f611f35-6f92-53c6-bd51-1739e0b8de7c
-- title:
--   Lost Notebook formalization support module Upstream.EtaSL2Transform
-- statement:
--   Support module `RNotes.Upstream.EtaSL2Transform` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 22 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.Upstream.EtaSL2Transform of the rnote repository at 10f18208.

import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ModularForms.Discriminant
import Definitions.hex_fe.hex_82.Def_RNotes_Upstream_DedekindPhase

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# The transformation law of the Dedekind eta function under SL₂(ℤ)

For `γ = (a b; c d) ∈ SL₂(ℤ)` with `c > 0` and `z ∈ ℍ`,
`η(γ z) = exp(π i φ(γ) / 12) · √(-i (c z + d)) · η(z)` with the Rademacher phase
`φ(γ) = (a + d)/c - 12 s(d, c)` (`law`). Also `η(z + m) = exp(π i m / 12) η(z)` (`eta_add_int`),
`η(-1/z) = √(-i z) η(z)` (`eta_S_smul`) and the product rule for principal square roots
(`sqrt_mul_sqrt_eq`). The law is proved by induction on `c` along the Euclidean algorithm.

Source: the Prove2Me solutions of `ModularForm.eta_specialLinearGroup_smul`,
`ModularForm.eta_add_intCast`, `ModularForm.eta_modular_S_smul` and
`Complex.sqrt_mul_sqrt_eq_of_re_pos`, as published in `anthropics/fermats-last-theorem`
(Apache-2.0). Copied with the platform wrappers removed and the declarations moved into this
namespace.
-/

set_option autoImplicit false

/- The source proofs were checked with this elaboration option (their project default). -/
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open Complex ModularGroup RNotes.Upstream.DedekindSum

open UpperHalfPlane hiding I

open scoped ModularForm MatrixGroups Real

namespace RNotes.Upstream.EtaSL2

lemma sqrt_sq (a : ℂ) : Complex.sqrt a ^ 2 = a := by
  have h := cpow_nat_inv_pow a two_ne_zero
  rw [Complex.sqrt]
  norm_num at h ⊢
  exact h

lemma sqrt_re (a : ℂ) : (Complex.sqrt a).re = √((‖a‖ + a.re) / 2) := by
  rw [Complex.sqrt]; exact cpow_inv_two_re a

lemma abs_sqrt_im (a : ℂ) : |(Complex.sqrt a).im| = √((‖a‖ - a.re) / 2) := by
  rw [Complex.sqrt]; exact abs_cpow_inv_two_im a

lemma sqrt_re_pos {a : ℂ} (ha : 0 < a.re) : 0 < (Complex.sqrt a).re := by
  rw [sqrt_re]
  apply Real.sqrt_pos_of_pos
  have := norm_nonneg a
  linarith

lemma abs_sqrt_im_lt_re {a : ℂ} (ha : 0 < a.re) : |(Complex.sqrt a).im| < (Complex.sqrt a).re := by
  rw [sqrt_re, abs_sqrt_im]
  apply Real.sqrt_lt_sqrt
  · have := re_le_norm a
    linarith
  · linarith

lemma eq_of_sq_eq_sq_of_re_pos {s t : ℂ} (h : s ^ 2 = t ^ 2) (hs : 0 < s.re) (ht : 0 < t.re) :
    s = t := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · exact h
  · exfalso
    rw [h, neg_re] at hs
    linarith

lemma neg_I_mul_re (ζ : ℂ) : (-I * ζ).re = ζ.im := by simp

lemma sqrt_neg_I_mul_re_pos {x : ℂ} (hx : |x.im| < x.re) : 0 < (Complex.sqrt (-I) * x).re := by
  rw [Complex.sqrt_neg_I, mul_assoc, re_ofReal_mul]
  have h2 : (0 : ℝ) < √(2⁻¹) := Real.sqrt_pos_of_pos (by norm_num)
  have : ((1 - I) * x).re = x.re + x.im := by simp [mul_re, sub_re, sub_im]
  rw [this]
  exact mul_pos h2 (by cases abs_lt.1 hx; linarith)

theorem sqrt_mul_sqrt_eq {u v w : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) (hw : 0 < w.re)
    (h : u * v = -I * w) : Complex.sqrt u * Complex.sqrt v = Complex.sqrt (-I) * Complex.sqrt w := by
  apply eq_of_sq_eq_sq_of_re_pos
  · rw [mul_pow, mul_pow, sqrt_sq, sqrt_sq, sqrt_sq, sqrt_sq, h]
  · have h1 := abs_sqrt_im_lt_re hu
    have h2 := abs_sqrt_im_lt_re hv
    rw [mul_re]
    have : |(Complex.sqrt u).im * (Complex.sqrt v).im| < (Complex.sqrt u).re * (Complex.sqrt v).re := by
      rw [abs_mul]
      exact mul_lt_mul'' h1 h2 (abs_nonneg _) (abs_nonneg _)
    have := (abs_lt.1 this).2
    linarith [(abs_lt.1 ‹|(Complex.sqrt u).im * (Complex.sqrt v).im| < _›).1]
  · exact sqrt_neg_I_mul_re_pos (abs_sqrt_im_lt_re hw)

lemma sqrt_I_inv : (Complex.sqrt I)⁻¹ = Complex.sqrt (-I) := by
  rw [Complex.sqrt_neg_I, Complex.sqrt_I]
  have hs : (√(2⁻¹) : ℝ) ^ 2 = 2⁻¹ := Real.sq_sqrt (by norm_num)
  refine inv_eq_of_mul_eq_one_right ?_
  rw [show (((√(2⁻¹) : ℝ) : ℂ) * (1 + I)) * (((√(2⁻¹) : ℝ) : ℂ) * (1 - I))
      = (((√(2⁻¹) : ℝ) ^ 2 : ℝ) : ℂ) * (1 - I ^ 2) by push_cast; ring, hs, I_sq]
  push_cast
  ring

lemma sqrt_I_inv_mul_sqrt (z : ℍ) : (Complex.sqrt I)⁻¹ * Complex.sqrt (z : ℂ) = Complex.sqrt (-I * z) := by
  rw [sqrt_I_inv]
  apply eq_of_sq_eq_sq_of_re_pos
  · rw [mul_pow, sqrt_sq, sqrt_sq, sqrt_sq]
  ·
    rw [Complex.sqrt_neg_I, mul_assoc, re_ofReal_mul]
    have hz : Complex.sqrt (z : ℂ) = √((‖(z : ℂ)‖ + (z : ℂ).re) / 2) + √((‖(z : ℂ)‖ - (z : ℂ).re) / 2) * I := by
      rw [Complex.sqrt_eq_real_add_ite, if_pos (by exact_mod_cast z.2.le), one_mul]
    have hx : 0 ≤ √((‖(z : ℂ)‖ + (z : ℂ).re) / 2) := Real.sqrt_nonneg _
    have hy : 0 < √((‖(z : ℂ)‖ - (z : ℂ).re) / 2) := by
      apply Real.sqrt_pos_of_pos
      have h1 : (z : ℂ).re < ‖(z : ℂ)‖ := by
        refine lt_of_le_of_ne (re_le_norm _) fun h => ?_
        have h0 : (z : ℂ).im = 0 := ((Complex.re_eq_norm).1 h).2.symm
        exact z.2.ne' (by simpa using h0)
      linarith
    have : ((1 - I) * Complex.sqrt (z : ℂ)).re
        = √((‖(z : ℂ)‖ + (z : ℂ).re) / 2) + √((‖(z : ℂ)‖ - (z : ℂ).re) / 2) := by
      rw [hz]; simp [mul_re, sub_re, sub_im]
    rw [this]
    exact mul_pos (Real.sqrt_pos_of_pos (by norm_num)) (by linarith)
  · exact sqrt_re_pos (by rw [neg_I_mul_re]; exact z.2)

lemma coe_S_smul (z : ℍ) : ((ModularGroup.S • z : ℍ) : ℂ) = -(z : ℂ)⁻¹ := by
  rw [modular_S_smul]; simp [inv_neg]

lemma eta_S_smul (z : ℍ) : η (((ModularGroup.S • z : ℍ) : ℂ)) = Complex.sqrt (-I * z) * η z := by
  have he : η (-(z : ℂ)⁻¹) = (Complex.sqrt I)⁻¹ * (Complex.sqrt z * η z) := by
    simpa [neg_div] using ModularForm.eta_comp_eq_csqrt_I_inv z.2
  rw [coe_S_smul, he, ← mul_assoc, sqrt_I_inv_mul_sqrt]

lemma eta_add_int (z : ℂ) (m : ℤ) : η (z + m) = cexp (π * I * m / 12) * η z := by
  unfold ModularForm.eta
  have hq : Function.Periodic.qParam 24 (z + m) = cexp (π * I * m / 12) * Function.Periodic.qParam 24 z := by
    simp only [Function.Periodic.qParam, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hp : (fun n => 1 - ModularForm.eta_q n (z + m)) = fun n => 1 - ModularForm.eta_q n z := by
    funext n
    rw [ModularForm.eta_q_eq_cexp, ModularForm.eta_q_eq_cexp]
    congr 1
    rw [show 2 * π * I * (n + 1) * (z + m) = 2 * π * I * (n + 1) * z + ((n + 1) * m : ℤ) * (2 * π * I) by
      push_cast; ring, Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  rw [hq, hp]
  ring

lemma eta_T_zpow_smul (z : ℍ) (m : ℤ) :
    η (((ModularGroup.T ^ m • z : ℍ) : ℂ)) = cexp (π * I * m / 12) * η z := by
  rw [modular_T_zpow_smul, coe_vadd, add_comm]
  exact_mod_cast eta_add_int z m

lemma sqrt_neg_I_eq_cexp : Complex.sqrt (-I) = cexp (-(π * I / 4)) := by
  rw [sqrt_eq_exp (neg_ne_zero.2 I_ne_zero), Complex.log_neg_I]
  congr 1
  ring

def phi (γ : SL(2, ℤ)) : ℚ :=
  ((γ 0 0 + γ 1 1 : ℤ) : ℚ) / (((γ 1 0 : ℤ).toNat : ℕ) : ℚ) - 12 * dedekindSum (γ 1 1) (γ 1 0 : ℤ).toNat

def Law (γ : SL(2, ℤ)) : Prop :=
  ∀ z : ℍ, η (((γ • z : ℍ) : ℂ)) =
    cexp (π * I / 12 * (phi γ : ℂ)) * Complex.sqrt (-I * ((γ 1 0 : ℤ) * (z : ℂ) + (γ 1 1 : ℤ))) * η z

lemma det_eq (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have := γ.det_coe; rwa [Matrix.det_fin_two] at this

lemma law_of_c_eq_one (γ : SL(2, ℤ)) (hc : (γ 1 0 : ℤ) = 1) : Law γ := by
  intro z
  have hdet := det_eq γ
  rw [hc, mul_one] at hdet
  have hγ : γ = ModularGroup.T ^ (γ 0 0) * ModularGroup.S * ModularGroup.T ^ (γ 1 1) := by
    ext i j
    simp only [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, ModularGroup.coe_S]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hc]
    linarith
  have hphi : (phi γ : ℂ) = (γ 0 0 : ℤ) + (γ 1 1 : ℤ) := by
    unfold phi
    rw [hc, Int.toNat_one, RNotes.Upstream.DedekindSum.radPhi_base]
    push_cast; ring
  rw [hphi]
  conv_lhs => rw [hγ]
  rw [mul_smul, mul_smul, eta_T_zpow_smul, eta_S_smul, eta_T_zpow_smul, modular_T_zpow_smul, coe_vadd, hc]
  push_cast
  rw [mul_add (π * I / 12), Complex.exp_add]
  ring_nf

lemma law_step (γ : SL(2, ℤ)) (hc : 2 ≤ (γ 1 0 : ℤ))
    (ih : ∀ γ' : SL(2, ℤ), 0 < (γ' 1 0 : ℤ) → (γ' 1 0 : ℤ) < γ 1 0 → Law γ') : Law γ := by

  set a : ℤ := γ 0 0 with ha
  set b : ℤ := γ 0 1 with hb
  set c : ℤ := γ 1 0 with hcdef
  set d : ℤ := γ 1 1 with hd
  have hdet : a * d - b * c = 1 := det_eq γ
  have hc0 : 0 < c := by linarith

  set q : ℤ := -((-d) / c) with hq
  set r : ℤ := q * c - d with hr
  have hr_eq : r = (-d) % c := by
    have := Int.emod_add_mul_ediv (-d) c
    rw [hr, hq]; linarith
  have hr0 : 0 ≤ r := hr_eq ▸ Int.emod_nonneg _ hc0.ne'
  have hrc : r < c := hr_eq ▸ Int.emod_lt_of_pos _ hc0
  have hr_ne : r ≠ 0 := by
    intro h0

    have hcd : c ∣ d := ⟨q, by linarith [h0]⟩
    have : c ∣ 1 := by
      rw [← hdet]; exact Dvd.dvd.sub (Dvd.dvd.mul_left hcd a) (Dvd.intro_left _ rfl)
    have := Int.le_of_dvd one_pos this
    linarith
  have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_ne)

  let γ₁ : SL(2, ℤ) := ⟨!![q * a - b, a; r, c], by
    rw [Matrix.det_fin_two_of]; linear_combination hdet⟩
  have hγ₁10 : (γ₁ 1 0 : ℤ) = r := rfl
  have hγ₁11 : (γ₁ 1 1 : ℤ) = c := rfl
  have hγ₁00 : (γ₁ 0 0 : ℤ) = q * a - b := rfl
  have hγ : γ = γ₁ * (ModularGroup.S * ModularGroup.T ^ q) := by
    ext i j
    simp only [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, ModularGroup.coe_S, γ₁]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ← ha, ← hb, ← hcdef, ← hd, hr] <;> ring
  have ih₁ : Law γ₁ := ih γ₁ (hγ₁10 ▸ hrpos) (hγ₁10 ▸ hrc)
  intro z
  show η ((γ • z : ℍ) : ℂ) = cexp (π * I / 12 * (phi γ : ℂ)) * Complex.sqrt (-I * ((c : ℂ) * (z : ℂ) + d)) * η z

  set w : ℍ := ModularGroup.S • (ModularGroup.T ^ q • z) with hw
  have hwc : (w : ℂ) = -((z : ℂ) + q)⁻¹ := by
    rw [hw, coe_S_smul, modular_T_zpow_smul, coe_vadd]; push_cast; ring
  have hzq : (z : ℂ) + q ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; exact z.2.ne' this
  have hu : 0 < (-I * ((r : ℂ) * (w : ℂ) + c)).re := by
    rw [neg_I_mul_re]
    have : ((r : ℂ) * (w : ℂ) + c).im = r * w.im := by simp
    rw [this]; exact mul_pos (by exact_mod_cast hrpos) w.2
  have hv : 0 < (-I * ((z : ℂ) + q)).re := by
    rw [neg_I_mul_re]; simpa using z.2
  have hw' : 0 < (-I * ((c : ℂ) * (z : ℂ) + d)).re := by
    rw [neg_I_mul_re]
    have : ((c : ℂ) * (z : ℂ) + d).im = c * z.im := by simp
    rw [this]; exact mul_pos (by exact_mod_cast hc0) z.2
  have hdq : (d : ℂ) = q * c - r := by rw [hr]; push_cast; ring
  have hprod : (-I * ((r : ℂ) * (w : ℂ) + c)) * (-I * ((z : ℂ) + q)) = -I * (-I * ((c : ℂ) * (z : ℂ) + d)) := by
    have e1 : (-I * ((r : ℂ) * (w : ℂ) + c)) * (-I * ((z : ℂ) + q))
        = I ^ 2 * (((r : ℂ) * (w : ℂ) + c) * ((z : ℂ) + q)) := by ring
    have e2 : ((r : ℂ) * (w : ℂ) + c) * ((z : ℂ) + q) = -r + c * ((z : ℂ) + q) := by
      rw [hwc]; field_simp
    have e3 : -I * (-I * ((c : ℂ) * (z : ℂ) + d)) = I ^ 2 * ((c : ℂ) * (z : ℂ) + d) := by ring
    rw [e1, e2, e3, I_sq, hdq]
    ring

  have hL : (γ • z : ℍ) = γ₁ • w := by rw [hγ, mul_smul, mul_smul]
  have hηw : η (w : ℂ) = Complex.sqrt (-I * ((z : ℂ) + q)) * (cexp (π * I * q / 12) * η z) := by
    rw [hw, eta_S_smul, eta_T_zpow_smul, modular_T_zpow_smul, coe_vadd]; push_cast; ring_nf
  rw [hL, ih₁ w, hγ₁10, hγ₁11, hηw]
  rw [show ∀ A B C D E : ℂ, A * B * (C * (D * E)) = A * D * (B * C) * E from fun _ _ _ _ _ => by ring,
    sqrt_mul_sqrt_eq hu hv hw' hprod, sqrt_neg_I_eq_cexp]

  have hstep := RNotes.Upstream.DedekindSum.radPhi_step c.toNat r.toNat (by omega) (by omega) a b d q
    (by rw [Int.toNat_of_nonneg hr0, Int.toNat_of_nonneg hc0.le]) (by rw [Int.toNat_of_nonneg hc0.le]; exact hdet)
  rw [Int.toNat_of_nonneg hc0.le] at hstep
  have e0 : phi γ = ((a + d : ℤ) : ℚ) / ((c.toNat : ℕ) : ℚ) - 12 * dedekindSum d c.toNat := rfl
  have e1 : phi γ₁ = ((q * a - b + c : ℤ) : ℚ) / ((r.toNat : ℕ) : ℚ) - 12 * dedekindSum c r.toNat := rfl
  have hphi : (phi γ : ℂ) = (phi γ₁ : ℂ) + q - 3 := by
    rw [e0, e1, hstep]; push_cast; ring
  rw [hphi, show π * I / 12 * ((phi γ₁ : ℂ) + q - 3) = π * I / 12 * (phi γ₁ : ℂ) + π * I * q / 12 + -(π * I / 4) by ring,
    Complex.exp_add, Complex.exp_add]
  ring

theorem law (γ : SL(2, ℤ)) (hc : 0 < (γ 1 0 : ℤ)) : Law γ := by
  suffices h : ∀ n : ℕ, ∀ γ : SL(2, ℤ), 0 < (γ 1 0 : ℤ) → (γ 1 0 : ℤ).toNat = n → Law γ from
    h _ γ hc rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
    intro γ hc hn
    rcases lt_or_ge (γ 1 0 : ℤ) 2 with h1 | h2
    · exact law_of_c_eq_one γ (by omega)
    · exact law_step γ h2 fun γ' h' hlt => ihn _ (by omega) γ' h' rfl

end RNotes.Upstream.EtaSL2

end


