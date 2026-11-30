-- Prove2me | Definitions.hex_e8.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFormsEqZeroOfPeriodSubConjCoboundary
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFormsEqZeroOfPeriodSubConjCoboundary
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T16:48:12.333485+00:00
-- url     : https://prove2.me/theorems/e8571985-49a8-59e4-97ea-3a24580cb887
-- title:
--   Cusp Forms Eq Zero Of Period Sub Conj Coboundary
-- statement:
--   Definitions and structural lemmas for Cusp Forms Eq Zero Of Period Sub Conj Coboundary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CuspFormsEqZeroOfPeriodSubConjCoboundary.lean

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_89.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerPeriodCocycleMemCocyclesAndEqStatement
import Definitions.hex_dc.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DecayAtCusp
import Definitions.hex_7e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFormEqZeroOfPeriodicOfBound
import Definitions.hex_88.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalPolyDegreeSlashAction
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PolyDegreeSlashActionRightActionProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
namespace GlobalTheory.HeckeFamilyMatrices.Positivity
noncomputable def segPt (τ : ℍ) (t : ℝ) : ℍ :=
  ⟨Complex.I + ((Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ) : ℂ) * ((τ : ℂ) - Complex.I), by
    have h0 := (Set.projIcc (0 : ℝ) 1 zero_le_one t).2.1
    have h1 := (Set.projIcc (0 : ℝ) 1 zero_le_one t).2.2
    have h2 := τ.im_pos
    simp only [Complex.add_im, Complex.I_im, Complex.mul_im, Complex.ofReal_re, Complex.sub_im,
      Complex.ofReal_im, zero_mul, add_zero, UpperHalfPlane.coe_im]
    rcases h1.eq_or_lt with h | h
    · rw [h]; linarith
    · nlinarith [mul_nonneg h0 h2.le]⟩
end GlobalTheory.HeckeFamilyMatrices.Positivity


