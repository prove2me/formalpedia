-- Prove2me | Definitions.hex_d2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeckeTranslateOfMemSpanFixedTranslates
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeckeTranslateOfMemSpanFixedTranslates
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T02:45:16.767921+00:00
-- url     : https://prove2.me/theorems/d2819304-17dd-505a-b93c-3bab2fbe2297
-- title:
--   Exists Hecke Translate Of Mem Span Fixed Translates
-- statement:
--   Definitions and structural lemmas for Exists Hecke Translate Of Mem Span Fixed Translates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsHeckeTranslateOfMemSpanFixedTranslates.lean

import Mathlib
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_ef.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeActsByScalarCommutative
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
namespace GlobalTheory.SphTheta.AvgHecke
open GlobalTheory.PRep
end GlobalTheory.SphTheta.AvgHecke
end


