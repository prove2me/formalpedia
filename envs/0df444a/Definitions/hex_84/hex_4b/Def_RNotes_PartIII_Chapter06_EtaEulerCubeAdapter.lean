-- Prove2me | Definitions.hex_84.hex_4b.Def_RNotes_PartIII_Chapter06_EtaEulerCubeAdapter
-- name    : RNotes_PartIII_Chapter06_EtaEulerCubeAdapter
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T20:20:21.426745+00:00
-- url     : https://prove2.me/theorems/844b909d-7bfe-54f6-99db-edee2e3e358d
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.EtaEulerCubeAdapter
-- statement:
--   Support module `RNotes.PartIII.Chapter06.EtaEulerCubeAdapter` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 4 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.EtaEulerCubeAdapter of the rnote repository at 0b235231.

import Definitions.hex_06.hex_ce.Def_RNotes_Foundation_JacobiWeightedCubeBilateral
import Definitions.hex_09.hex_e0.Def_RNotes_PartIII_Chapter06_EtaThetaWeightedBridge
import Definitions.hex_b2.hex_7f.Def_RNotes_PartIII_Chapter06_EtaProductPhase

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
UNCOMPILED production bridge, deliberately kept outside the checked leaf.
The pinned RNotes and qseries dependency closure is not installed here.
This file needs the lead's real-project import rewrite, compilation, and
declaration-by-declaration axiom audit before it can close an eta obligation.
It adds no modularity hypothesis and does not redefine the original target.
-/

namespace RNotes.PartIII.Chapter06.EtaThetaDerivative
open Complex EtaProductPhase

theorem eulerFunction_eq_eulerProduct (t : ℂ) :
    RNotes.eulerFunction t = eulerProduct t := by
  simp only [RNotes.eulerFunction, RNotes.qPochhammerInfinity,
    RNotes.qPochhammerFactor, eulerProduct]
  apply tprod_congr
  intro n
  rw [pow_succ']

theorem weightedTermLiteral_eq_weightedTerm (t : ℂ) (n : ℤ) :
    weightedTermLiteral t n = RNotes.JacobiWeightedCube.weightedTerm t n := rfl

theorem norm_q_lt_one {τ : ℂ} (hτ : 0 < τ.im) : ‖q τ‖ < 1 := by
  rw [q, Complex.norm_exp, Real.exp_lt_one_iff]
  have hr : (2 * (Real.pi : ℂ) * I * τ).re = -2 * Real.pi * τ.im := by
    simp [Complex.mul_re, Complex.mul_im] <;> ring
  rw [hr]
  exact mul_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hτ

/-- The exact remaining product/series identification. Unlike an eta-S
premise, its only hypothesis is the original upper-half-plane domain. -/
theorem derivativeKernel_eq_etaProduct_cube {τ : ℂ} (hτ : 0 < τ.im) :
    derivativeKernel τ = (2 * (Real.pi : ℂ) * I) * etaProduct τ ^ 3 := by
  have hc := RNotes.JacobiWeightedCube.eulerFunction_cube_bilateral (q τ)
    (norm_q_lt_one hτ)
  rw [eulerFunction_eq_eulerProduct] at hc
  have hs : (∑' n : ℤ, weightedTermLiteral (q τ) n) = eulerProduct (q τ) ^ 3 := by
    simpa only [weightedTermLiteral_eq_weightedTerm] using hc.symm
  rw [derivativeKernel_eq_weightedSeries]
  change (2 * (Real.pi : ℂ) * I) * exp ((Real.pi : ℂ) * I * τ / 4) *
    (∑' n : ℤ, weightedTermLiteral (q τ) n) = _
  rw [hs, etaProduct, mul_pow, ← Complex.exp_nat_mul]
  have he : (3 : ℂ) * ((Real.pi : ℂ) * I * τ / 12) =
      (Real.pi : ℂ) * I * τ / 4 := by ring
  rw [Nat.cast_ofNat, he]
  ring

end RNotes.PartIII.Chapter06.EtaThetaDerivative


