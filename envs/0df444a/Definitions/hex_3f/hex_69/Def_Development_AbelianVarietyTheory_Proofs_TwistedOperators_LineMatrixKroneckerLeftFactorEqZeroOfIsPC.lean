-- Prove2me | Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineMatrixKroneckerLeftFactorEqZeroOfIsPC
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineMatrixKroneckerLeftFactorEqZeroOfIsPC
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T07:49:00.209196+00:00
-- url     : https://prove2.me/theorems/3f69cb66-fd6e-4a20-881d-2e2410dc30ca
-- title:
--   Line Matrix Kronecker Left Factor Eq Zero Of Is PC
-- statement:
--   Definitions and structural lemmas for Line Matrix Kronecker Left Factor Eq Zero Of Is PC, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineMatrixKroneckerLeftFactorEqZeroOfIsPC.lean

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FockDeg
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial Matrix
section General
variable {σ : Type}
end General
section Lines
variable {p q r s : ℕ}
def upOp (M : Matrix (Ln p q r s) (Ln p q r s) ℂ) : Module.End ℂ (Pol p q r s) :=
  ∑ l, ∑ l', (if linePos l then M l l' else 0) • LinearMap.mulLeft ℂ (X l * X l')
def downOp (M : Matrix (Ln p q r s) (Ln p q r s) ℂ) : Module.End ℂ (Pol p q r s) :=
  ∑ l, ∑ l', (if linePos l then 0 else -M l l') •
    ((pderiv l).toLinearMap * (pderiv l').toLinearMap : Module.End ℂ (Pol p q r s))
def kr1 (r s : ℕ) (Z : Mat p q) : Matrix (Ln p q r s) (Ln p q r s) ℂ :=
  Matrix.kroneckerMap (· * ·) Z (1 : Mat r s)
def kr2 (p q : ℕ) (Z : Mat r s) : Matrix (Ln p q r s) (Ln p q r s) ℂ :=
  Matrix.kroneckerMap (· * ·) (1 : Mat p q) Z
end Lines
end GlobalTheory.FockDeg


