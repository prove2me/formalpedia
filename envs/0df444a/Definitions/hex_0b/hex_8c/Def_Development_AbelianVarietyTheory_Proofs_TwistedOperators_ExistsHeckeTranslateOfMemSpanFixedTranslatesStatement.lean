-- Prove2me | Definitions.hex_0b.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeckeTranslateOfMemSpanFixedTranslatesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeckeTranslateOfMemSpanFixedTranslatesStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T03:09:12.907378+00:00
-- url     : https://prove2.me/theorems/0b8c5776-375b-5a8e-ab7b-9fbbefccc110
-- title:
--   Exists Hecke Translate Of Mem Span Fixed Translates Statement
-- statement:
--   Definitions and structural lemmas for Exists Hecke Translate Of Mem Span Fixed Translates Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsHeckeTranslateOfMemSpanFixedTranslatesStatement.lean

import Mathlib
import Definitions.hex_d2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeckeTranslateOfMemSpanFixedTranslates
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


