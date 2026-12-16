-- Prove2me | Definitions.hex_b2.hex_96.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_EvalEqZeroOfCommonZero
-- name    : Development_WeilBound_CoreStatements_CommonZeroEvaluation_EvalEqZeroOfCommonZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T12:48:24.61748+00:00
-- url     : https://prove2.me/theorems/b296b329-fdde-5270-8c34-630e94b37919
-- title:
--   Eval Eq Zero Of Common Zero
-- statement:
--   Definitions and structural lemmas for Eval Eq Zero Of Common Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/EvalEqZeroOfCommonZero.lean

import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
namespace ModelDimension.ChowFactor
noncomputable section
variable {n : ℕ}
def shiftHom (x c : Fin n → ℂ) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  aeval (fun j => X j - C (c j) * linForm x)
variable {e : ℕ}
def firstSub (v : Fin e × Fin n → ℂ) (ij : Fin (e + 1) × Fin n) : MvPolynomial (Fin n) ℂ :=
  Fin.cases (motive := fun _ => MvPolynomial (Fin n) ℂ) (X ij.2) (fun i => C (v (i, ij.2))) ij.1
def sectionPoly (g : MvPolynomial (Fin (e + 1) × Fin n) ℂ) (v : Fin e × Fin n → ℂ) :
    MvPolynomial (Fin n) ℂ :=
  aeval (firstSub v) g
end
end ModelDimension.ChowFactor


