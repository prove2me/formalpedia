-- Prove2me | Definitions.hex_de.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelFormValueTorusGeneratorFirstGroupStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelFormValueTorusGeneratorFirstGroupStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T02:58:38.853605+00:00
-- url     : https://prove2.me/theorems/de938a49-2697-5498-8021-18c32a29db1d
-- title:
--   Mixed Model Form Value Torus Generator First Group Statement
-- statement:
--   Definitions and structural lemmas for Mixed Model Form Value Torus Generator First Group Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MixedModelFormValueTorusGeneratorFirstGroupStatement.lean

import Mathlib
import Definitions.hex_5e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelFormValueTorusGeneratorFirstGroup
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


