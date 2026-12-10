-- Prove2me | Definitions.hex_15.hex_f1.Def_RNotes_P2M_PartI_lemma_14_4_2_aux
-- name    : RNotes_P2M_PartI_lemma_14_4_2_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T19:17:34.192195+00:00
-- url     : https://prove2.me/theorems/15f18ba6-4786-5d67-bff4-3c7f6ca7bd80
-- title:
--   Lost Notebook formalization support module P2M.PartI.lemma_14_4_2_aux
-- statement:
--   Support module `RNotes.P2M.PartI.lemma_14_4_2_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 7 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.lemma_14_4_2_aux of the rnote repository at 2f29395f.

import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_12.hex_63.Def_RNotes_PartIII_Chapter06_EtaSTTransform
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliary machinery for `lemma_14_4_2`

The reciprocal-parameter transformation of the eta quotient.  We reduce the
book's `f(-q)` to Mathlib's Dedekind eta via `f(-e^{2πiz}) = e^{-πiz/12} η(z)`,
apply the proved eta S-transform at `z` and `z/5`, and evaluate the half-power
factors on the positive real axis.
-/
open scoped BigOperators
open UpperHalfPlane
open RNotes.PartIII.Chapter06
namespace RamanujanLostNotebook.PartI

private lemma e1442_I_sq : Complex.I * Complex.I = -1 := by
  rw [← Complex.I_sq]
  norm_num

/-- `2πi · (i · x/π) = -2x`. -/
private lemma e1442_two_pi_I_mul (x : ℝ) :
    (2 * (Real.pi : ℂ) * Complex.I * (Complex.I * ((x / Real.pi : ℝ) : ℂ))) =
      ((-2 * x : ℝ) : ℂ) := by
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (Complex.I * ((x / Real.pi : ℝ) : ℂ))) =
      (2 * (Real.pi : ℂ) * (Complex.I * Complex.I) * ((x / Real.pi : ℝ) : ℂ)) by ring]
  rw [e1442_I_sq]
  push_cast
  field_simp [Real.pi_ne_zero]

/-- `-πi · (i · x/π) / 12 = x/12`. -/
private lemma e1442_neg_pi_I_mul (x : ℝ) :
    (-(Real.pi : ℂ) * Complex.I * (Complex.I * ((x / Real.pi : ℝ) : ℂ)) / 12) =
      ((x / 12 : ℝ) : ℂ) := by
  rw [show (-(Real.pi : ℂ) * Complex.I * (Complex.I * ((x / Real.pi : ℝ) : ℂ)) / 12) =
      (-(Real.pi : ℂ) * (Complex.I * Complex.I) * ((x / Real.pi : ℝ) : ℂ)) / 12 by ring]
  rw [e1442_I_sq]
  push_cast
  field_simp [Real.pi_ne_zero]

/-- Bridge: the book's `eulerF` at `exp(2πiz)` is the eta function times a phase. -/
theorem e1442_eulerF_exp_eq (z : ℂ) :
    eulerF (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)) =
      Complex.exp (-(Real.pi : ℂ) * Complex.I * z / 12) * ModularForm.eta z := by
  have h := RNotes.PartIII.Chapter06.EtaSTTransform.eta_eq_etaProduct z
  rw [RNotes.PartIII.Chapter06.EtaProductPhase.etaProduct_eq_pinned_definition] at h
  have hprod : (∏' k : ℕ,
        (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) *
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)) ^ k)) =
      ∏' n : ℕ,
        (1 - (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)) ^ (n + 1)) := by
    apply tprod_congr
    intro k
    rw [pow_succ']
  rw [eulerF, qPochInf, hprod, h, ← mul_assoc, ← Complex.exp_add]
  have he : -(Real.pi : ℂ) * Complex.I * z / 12 +
      2 * (Real.pi : ℂ) * Complex.I * z / 24 = 0 := by ring
  rw [he, Complex.exp_zero, one_mul]

/-- Bridge: `eulerF` of a real in the unit disk is the real product `qPochR`. -/
theorem e1442_eulerF_real (x : ℝ) (hx : |x| < 1) :
    eulerF (x : ℂ) = (RNotes.PartI.Chapter02.qPochR x x : ℂ) := by
  rw [eulerF, qPochInf]
  rw [RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast x x hx]
  rfl

/-- The half-power factors on the positive real axis. -/
theorem e1442_sfactor_ratio (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hprod : α * β = Real.pi ^ 2) :
    EtaSPhase.sFactor (Complex.I * (α / Real.pi : ℝ)) ^ 5 /
      EtaSPhase.sFactor (Complex.I * (α / Real.pi : ℝ) / 5) =
      (Real.sqrt 5 * α / β : ℂ) := by
  have hx : 0 < α / Real.pi := div_pos hα Real.pi_pos
  have hx0 : 0 ≤ α / Real.pi := hx.le
  have hneg : -Complex.I * (Complex.I * (α / Real.pi : ℝ)) = ((α / Real.pi : ℝ) : ℂ) := by
    rw [show -Complex.I * (Complex.I * (↑(α / Real.pi) : ℂ)) =
        (-Complex.I * Complex.I) * ↑(α / Real.pi) by ring]
    rw [show -Complex.I * Complex.I = (1 : ℂ) by rw [neg_mul, e1442_I_sq]; norm_num]
    ring
  have hneg5 : -Complex.I * (Complex.I * (α / Real.pi : ℝ) / 5) =
      (((α / Real.pi : ℝ) / 5) : ℂ) := by
    rw [show -Complex.I * (Complex.I * (↑(α / Real.pi) : ℂ) / 5) =
        (-Complex.I * Complex.I) * (↑(α / Real.pi) / 5) by ring]
    rw [show -Complex.I * Complex.I = (1 : ℂ) by rw [neg_mul, e1442_I_sq]; norm_num]
    ring
  have hs1 : EtaSPhase.sFactor (Complex.I * (α / Real.pi : ℝ)) =
      ((Real.sqrt (α / Real.pi) : ℝ) : ℂ) := by
    rw [EtaSPhase.sFactor, hneg]
    rw [show ((1 / 2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) by norm_num]
    rw [← Complex.ofReal_cpow hx0 (1 / 2 : ℝ)]
    rw [Real.sqrt_eq_rpow]
  have hs2 : EtaSPhase.sFactor (Complex.I * (α / Real.pi : ℝ) / 5) =
      ((Real.sqrt ((α / Real.pi : ℝ) / 5) : ℝ) : ℂ) := by
    rw [EtaSPhase.sFactor, hneg5]
    rw [show ((1 / 2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) by norm_num]
    rw [show (↑(α / Real.pi) / 5 : ℂ) = ↑((α / Real.pi) / 5) by push_cast; ring]
    rw [← Complex.ofReal_cpow (div_nonneg hx0 (by norm_num)) (1 / 2 : ℝ)]
    rw [Real.sqrt_eq_rpow]
  have hreal : Real.sqrt (α / Real.pi) ^ 5 / Real.sqrt ((α / Real.pi : ℝ) / 5) =
      Real.sqrt 5 * α / β := by
    have hdiv : Real.sqrt ((α / Real.pi : ℝ) / 5) =
        Real.sqrt (α / Real.pi) / Real.sqrt 5 := Real.sqrt_div hx0 5
    rw [hdiv]
    have h4 : Real.sqrt (α / Real.pi) ^ 4 = (α / Real.pi) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hx0]
    rw [show Real.sqrt (α / Real.pi) ^ 5 =
      Real.sqrt (α / Real.pi) ^ 4 * Real.sqrt (α / Real.pi) by ring, h4]
    have hαβ : α / β = (α / Real.pi) ^ 2 := by
      field_simp [hβ.ne', Real.pi_ne_zero]
      nlinarith [hprod]
    have hsqrtx : Real.sqrt (α / Real.pi) ≠ 0 := (Real.sqrt_pos.2 hx).ne'
    have hsqrt5 : Real.sqrt 5 ≠ 0 :=
      (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 5)).ne'
    field_simp [hsqrtx, hsqrt5]
    nlinarith [hprod]
  rw [hs1, hs2, ← Complex.ofReal_pow, ← Complex.ofReal_div]
  exact_mod_cast hreal

/-- The main complex identity (before taking real parts). -/
theorem e1442_main (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hprod : α * β = Real.pi ^ 2) :
    eulerF (Real.exp (-2 * β) : ℂ) ^ 5 /
        eulerF ((Real.exp (-2 * β) : ℂ) ^ 5) *
        (Real.log (Real.exp (-2 * β)) : ℂ) =
      (Real.sqrt 5 : ℂ) * eulerF (Real.exp (-2 * α) : ℂ) ^ 5 /
        eulerF (Real.rpow (Real.exp (-2 * α)) (1 / 5 : ℝ) : ℂ) *
        (Real.rpow (Real.exp (-2 * α)) (1 / 5 : ℝ) : ℂ) *
        (Real.log (Real.exp (-2 * α)) : ℂ) := by
  let z : ℂ := Complex.I * (α / Real.pi : ℝ)
  let T : ℂ := -1 / z
  have hz : z ∈ upperHalfPlaneSet := by
    change 0 < z.im
    dsimp [z]
    simp only [Complex.mul_im, Complex.I_im, Complex.I_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, zero_add]
    simpa using div_pos hα Real.pi_pos
  have hz5 : z / 5 ∈ upperHalfPlaneSet := by
    change 0 < (z / 5).im
    have : (z / 5).im = z.im / 5 := by simp
    rw [this]
    exact div_pos (show 0 < z.im from hz) (by norm_num)
  have hT : T = Complex.I * (β / Real.pi : ℝ) := by
    have ha : ((α / Real.pi : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_pos hα Real.pi_pos).ne'
    have hαβ' : ((α / Real.pi : ℝ) : ℂ) * ((β / Real.pi : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul]
      have h : (α / Real.pi : ℝ) * (β / Real.pi) = 1 := by
        field_simp [hα.ne', hβ.ne', Real.pi_ne_zero]
        nlinarith [hprod]
      rw [h]
      norm_num
    show -1 / (Complex.I * ((α / Real.pi : ℝ) : ℂ)) = _
    rw [div_eq_iff (mul_ne_zero Complex.I_ne_zero ha)]
    linear_combination hαβ' -
      ((α / Real.pi : ℝ) : ℂ) * ((β / Real.pi : ℝ) : ℂ) * Complex.I_sq
  have hq : (Real.exp (-2 * α) : ℂ) = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) := by
    have hzarg : (2 * (Real.pi : ℂ) * Complex.I * z) = ((-2 * α : ℝ) : ℂ) := by
      dsimp [z]
      exact e1442_two_pi_I_mul α
    rw [hzarg, ← Complex.ofReal_exp]
  have hQ : (Real.exp (-2 * β) : ℂ) = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * T) := by
    have hTarg : (2 * (Real.pi : ℂ) * Complex.I * T) = ((-2 * β : ℝ) : ℂ) := by
      rw [hT]
      exact e1442_two_pi_I_mul β
    rw [hTarg, ← Complex.ofReal_exp]
  have hQ5 : ((Real.exp (-2 * β) : ℂ) ^ 5) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (5 * T)) := by
    rw [hQ, ← Complex.exp_nat_mul]
    congr 1
    rw [hT]
    ring
  have hz5' : (z / 5 : ℂ) = Complex.I * (((α / 5) / Real.pi : ℝ) : ℂ) := by
    dsimp [z]
    push_cast
    ring
  have hzarg5 : (2 * (Real.pi : ℂ) * Complex.I * (z / 5)) = ((-2 * α / 5 : ℝ) : ℂ) := by
    rw [hz5', e1442_two_pi_I_mul (α / 5), Complex.ofReal_inj]
    ring
  have hq15R : (Real.rpow (Real.exp (-2 * α)) (1 / 5 : ℝ) : ℂ) =
      ((Real.exp (-2 * α / 5) : ℝ) : ℂ) := by
    rw [Complex.ofReal_inj]
    show Real.exp (-2 * α) ^ (1 / 5 : ℝ) = Real.exp (-2 * α / 5)
    rw [← Real.exp_mul, show -2 * α * (1 / 5 : ℝ) = -2 * α / 5 by ring]
  have hq15 : (Real.rpow (Real.exp (-2 * α)) (1 / 5 : ℝ) : ℂ) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z / 5)) := by
    rw [hq15R, hzarg5, Complex.ofReal_exp]
  have hetaT : ModularForm.eta T = EtaSPhase.sFactor z * ModularForm.eta z :=
    RNotes.PartIII.Chapter06.EtaSTTransform.eta_S hz
  have h5T : 5 * T = -1 / (z / 5) := by
    show 5 * (-1 / z) = -1 / (z / 5)
    rw [div_div_eq_mul_div]
    ring
  have heta5T : ModularForm.eta (5 * T) =
      EtaSPhase.sFactor (z / 5) * ModularForm.eta (z / 5) := by
    rw [h5T]
    exact RNotes.PartIII.Chapter06.EtaSTTransform.eta_S hz5
  have hEq : eulerF (Real.exp (-2 * α) : ℂ) =
      (Real.exp (α / 12) : ℂ) * ModularForm.eta z := by
    rw [hq, e1442_eulerF_exp_eq]
    congr 1
    have hphase : (-(Real.pi : ℂ) * Complex.I * z / 12) = ((α / 12 : ℝ) : ℂ) := by
      dsimp [z]
      exact e1442_neg_pi_I_mul α
    rw [hphase, ← Complex.ofReal_exp]
  have hEq15 : eulerF (Real.rpow (Real.exp (-2 * α)) (1 / 5 : ℝ) : ℂ) =
      (Real.exp (α / 60) : ℂ) * ModularForm.eta (z / 5) := by
    rw [hq15, e1442_eulerF_exp_eq]
    congr 1
    have hphase : (-(Real.pi : ℂ) * Complex.I * (z / 5) / 12) = ((α / 60 : ℝ) : ℂ) := by
      rw [hz5', e1442_neg_pi_I_mul (α / 5), show α / 5 / 12 = α / 60 by ring]
    rw [hphase, ← Complex.ofReal_exp]
  have hEQ : eulerF (Real.exp (-2 * β) : ℂ) =
      (Real.exp (β / 12) : ℂ) * ModularForm.eta T := by
    rw [hQ, e1442_eulerF_exp_eq]
    congr 1
    have hphase : (-(Real.pi : ℂ) * Complex.I * T / 12) = ((β / 12 : ℝ) : ℂ) := by
      rw [hT]
      exact e1442_neg_pi_I_mul β
    rw [hphase, ← Complex.ofReal_exp]
  have hEQ5 : eulerF ((Real.exp (-2 * β) : ℂ) ^ 5) =
      (Real.exp (5 * β / 12) : ℂ) * ModularForm.eta (5 * T) := by
    rw [hQ5, e1442_eulerF_exp_eq]
    congr 1
    have hphase : (-(Real.pi : ℂ) * Complex.I * (5 * T) / 12) =
        ((5 * β / 12 : ℝ) : ℂ) := by
      have h5T' : (5 * T : ℂ) = Complex.I * (((5 * β) / Real.pi : ℝ) : ℂ) := by
        rw [hT]
        push_cast
        ring
      rw [h5T', e1442_neg_pi_I_mul (5 * β)]
    rw [hphase, ← Complex.ofReal_exp]
  have hlogq : Real.log (Real.exp (-2 * α)) = -2 * α := Real.log_exp _
  have hlogQ : Real.log (Real.exp (-2 * β)) = -2 * β := Real.log_exp _
  -- abbreviations for the algebra
  set C : ℂ := (Real.exp (β / 12) : ℂ) with hCdef
  set D : ℂ := (Real.exp (5 * β / 12) : ℂ) with hDdef
  set A : ℂ := (Real.exp (α / 12) : ℂ) with hAdef
  set B : ℂ := (Real.exp (α / 60) : ℂ) with hBdef
  set E : ℂ := (Real.exp (-2 * α / 5) : ℂ) with hEdef
  set E' : ℂ := (Real.exp (2 * α / 5) : ℂ) with hE'def
  set e : ℂ := ModularForm.eta z with hedef
  set f : ℂ := ModularForm.eta (z / 5) with hfdef
  set s : ℂ := EtaSPhase.sFactor z with hsdef
  set t : ℂ := EtaSPhase.sFactor (z / 5) with htdef
  have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hCne : C ≠ 0 := by rw [hCdef]; exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have hDne : D ≠ 0 := by rw [hDdef]; exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have hAne : A ≠ 0 := by rw [hAdef]; exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have hBne : B ≠ 0 := by rw [hBdef]; exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have hene : e ≠ 0 := by rw [hedef]; exact ModularForm.eta_ne_zero hz
  have hfne : f ≠ 0 := by rw [hfdef]; exact ModularForm.eta_ne_zero hz5
  have hsne : s ≠ 0 := by rw [hsdef]; exact EtaSPhase.sFactor_ne_zero hz
  have htne : t ≠ 0 := by rw [htdef]; exact EtaSPhase.sFactor_ne_zero hz5
  have hC5 : C ^ 5 = D := by
    rw [hCdef, hDdef, ← Complex.ofReal_pow, ← Real.exp_nat_mul,
      show ((5 : ℕ) : ℝ) * (β / 12) = 5 * β / 12 by push_cast; ring]
  have hA5 : A ^ 5 = B * E' := by
    rw [hAdef, hBdef, hE'def, ← Complex.ofReal_pow, ← Real.exp_nat_mul,
      ← Complex.ofReal_mul, ← Real.exp_add,
      show ((5 : ℕ) : ℝ) * (α / 12) = α / 60 + 2 * α / 5 by push_cast; ring]
  have hEE' : E * E' = 1 := by
    rw [hEdef, hE'def, ← Complex.ofReal_mul, ← Real.exp_add,
      show -2 * α / 5 + 2 * α / 5 = 0 by ring, Real.exp_zero, Complex.ofReal_one]
  have hs : s ^ 5 / t = (Real.sqrt 5 * α / β : ℂ) := by
    rw [hsdef, htdef]
    dsimp [z]
    exact e1442_sfactor_ratio α β hα hβ hprod
  have hq15E : (Real.rpow (Real.exp (-2 * α)) (1 / 5 : ℝ) : ℂ) = E := hq15R
  have hQratio : eulerF (Real.exp (-2 * β) : ℂ) ^ 5 /
      eulerF ((Real.exp (-2 * β) : ℂ) ^ 5) =
      (Real.sqrt 5 * α / β : ℂ) * (e ^ 5 / f) := by
    rw [hEQ, hEQ5, hetaT, heta5T]
    calc
      (C * (s * e)) ^ 5 / (D * (t * f)) = (C ^ 5 * s ^ 5 * e ^ 5) / (D * t * f) := by
        ring
      _ = (D * s ^ 5 * e ^ 5) / (D * t * f) := by rw [hC5]
      _ = (s ^ 5 / t) * (e ^ 5 / f) := by
        rw [mul_assoc D, mul_assoc D, mul_div_mul_left _ _ hDne, mul_div_mul_comm]
      _ = (Real.sqrt 5 * α / β : ℂ) * (e ^ 5 / f) := by rw [hs]
  have hqratio : eulerF (Real.exp (-2 * α) : ℂ) ^ 5 /
      eulerF (Real.rpow (Real.exp (-2 * α)) (1 / 5 : ℝ) : ℂ) *
      (Real.rpow (Real.exp (-2 * α)) (1 / 5 : ℝ) : ℂ) = e ^ 5 / f := by
    rw [hEq, hEq15, hq15E]
    calc
      (A * e) ^ 5 / (B * f) * E = (A ^ 5 * e ^ 5) / (B * f) * E := by ring
      _ = (B * E' * e ^ 5) / (B * f) * E := by rw [hA5]
      _ = e ^ 5 / f := by
        rw [mul_assoc B, mul_div_mul_left _ _ hBne, mul_comm _ E, ← mul_div_assoc,
          ← mul_assoc, hEE', one_mul]
  calc
    eulerF (Real.exp (-2 * β) : ℂ) ^ 5 /
        eulerF ((Real.exp (-2 * β) : ℂ) ^ 5) *
        (Real.log (Real.exp (-2 * β)) : ℂ)
        = ((Real.sqrt 5 * α / β : ℂ) * (e ^ 5 / f)) * (-2 * β) := by
          rw [hQratio, hlogQ, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    _ = (Real.sqrt 5 : ℂ) * (e ^ 5 / f) * (-2 * α) := by
      have hββ : (β : ℂ) / β = 1 := div_self hβC
      linear_combination (-2 * (Real.sqrt 5 : ℂ) * α * (e ^ 5 / f)) * hββ
    _ = (Real.sqrt 5 : ℂ) *
          (eulerF (Real.exp (-2 * α) : ℂ) ^ 5 /
            eulerF (Real.rpow (Real.exp (-2 * α)) (1 / 5 : ℝ) : ℂ) *
            (Real.rpow (Real.exp (-2 * α)) (1 / 5 : ℝ) : ℂ)) * (-2 * α) := by
          rw [hqratio]
    _ = (Real.sqrt 5 : ℂ) * eulerF (Real.exp (-2 * α) : ℂ) ^ 5 /
          eulerF (Real.rpow (Real.exp (-2 * α)) (1 / 5 : ℝ) : ℂ) *
          (Real.rpow (Real.exp (-2 * α)) (1 / 5 : ℝ) : ℂ) *
          (Real.log (Real.exp (-2 * α)) : ℂ) := by
        rw [hlogq, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
        ring

end RamanujanLostNotebook.PartI


