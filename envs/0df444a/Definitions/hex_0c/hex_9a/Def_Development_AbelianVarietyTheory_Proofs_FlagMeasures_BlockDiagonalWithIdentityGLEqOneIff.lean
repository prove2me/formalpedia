-- Prove2me | Definitions.hex_0c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockDiagonalWithIdentityGLEqOneIff
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockDiagonalWithIdentityGLEqOneIff
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:38:16.711029+00:00
-- url     : https://prove2.me/theorems/0c9ae721-3a2e-5afe-9dea-8657f1da4e5a
-- title:
--   Block Diagonal With Identity GLEq One Iff
-- statement:
--   Definitions and structural lemmas for Block Diagonal With Identity GLEq One Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BlockDiagonalWithIdentityGLEqOneIff.lean

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_f9.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerJacquetIdempotentsPropertiesPrimeFieldStatement
import Definitions.hex_f2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerDimensionHarishChandraInductionMulStatement
import Definitions.hex_58.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BernsteinZelevinskyDerivativeGLnEqTwistedSumStatement
import Definitions.hex_b6.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicClassFunBlockDiagonalEqSumDerivativesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
noncomputable section
namespace GlobalTheory.GLm.GGSum
variable {g : ℕ} [Fact g.Prime]
def dirac (g n : ℕ) [Fact g.Prime] : Gn g n → ℂ := fun x => if x = 1 then 1 else 0
def dM {k : ℕ} (h : Mt g k) : Mt g (k + 1) :=
  fun i j => if (i : ℕ) < k ∧ (j : ℕ) < k then entN h i j else (1 : Mt g (k + 1)) i j
end GlobalTheory.GLm.GGSum


