-- Prove2me | Definitions.hex_e3.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UpperTriangularUnitaryLowerHalfBlockTriangular
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_UpperTriangularUnitaryLowerHalfBlockTriangular
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T15:53:48.772537+00:00
-- url     : https://prove2.me/theorems/e3b25f25-ef3b-53fd-813c-2c8a96078cdb
-- title:
--   Upper Triangular Unitary Lower Half Block Triangular
-- statement:
--   Definitions and structural lemmas for Upper Triangular Unitary Lower Half Block Triangular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UpperTriangularUnitaryLowerHalfBlockTriangular.lean

import Mathlib
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG GlobalTheory.Hk3 GlobalTheory.FinWeil GlobalTheory.SphTheta ValuativeRel Classical
open GlobalTheory.LFun (HasSatU IsSatVecU heckeVec)
open GlobalTheory.LGrp (bcParam extProd)
open GlobalTheory.WeilM (UG IsQuad Darboux symp sbClass SB IsWeilB IsWeilPair TestClass schr dbl diagCols)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalThetaInertPlace (str chi IsUnramAdd)
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.SphTheta.LowBlocks
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
variable {σ : L →+* L} {n : ℕ}
end GlobalTheory.SphTheta.LowBlocks


