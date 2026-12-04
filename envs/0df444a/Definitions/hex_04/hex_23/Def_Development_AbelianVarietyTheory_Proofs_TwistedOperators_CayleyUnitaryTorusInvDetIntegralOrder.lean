-- Prove2me | Definitions.hex_04.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CayleyUnitaryTorusInvDetIntegralOrder
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_CayleyUnitaryTorusInvDetIntegralOrder
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T17:07:00.887156+00:00
-- url     : https://prove2.me/theorems/04232906-8ab8-5ba9-99e3-b898531bde53
-- title:
--   Cayley Unitary Torus Inv Det Integral Order
-- statement:
--   Definitions and structural lemmas for Cayley Unitary Torus Inv Det Integral Order, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CayleyUnitaryTorusInvDetIntegralOrder.lean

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
namespace GlobalTheory.CayleyTorus
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
end GlobalTheory.CayleyTorus


