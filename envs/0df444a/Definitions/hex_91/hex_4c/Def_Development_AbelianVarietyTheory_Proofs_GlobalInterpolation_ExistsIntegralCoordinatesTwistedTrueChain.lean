-- Prove2me | Definitions.hex_91.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIntegralCoordinatesTwistedTrueChain
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIntegralCoordinatesTwistedTrueChain
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T16:25:40.065478+00:00
-- url     : https://prove2.me/theorems/914c9e1f-761f-596c-8802-10a7622292a3
-- title:
--   Exists Integral Coordinates Twisted True Chain
-- statement:
--   Definitions and structural lemmas for Exists Integral Coordinates Twisted True Chain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsIntegralCoordinatesTwistedTrueChain.lean

import Mathlib
import Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
import Definitions.hex_3a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CoP
import Definitions.hex_dc.hex_63.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalCoordsEvaluationLowerRowMapEqTensorBranchinStatement
import Definitions.hex_79.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LastStepIntegralFormLocalCoordsMemIntegralSpanStatement
import Definitions.hex_85.hex_71.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HyperplaneFormIntegralLocalCoordsMemIntegralSpanStatement
import Definitions.hex_c8.hex_db.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIntegralHyperplaneFormOfLocalCoordsIntegraStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr
  GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.PerQ.Co
end GlobalTheory.PerQ.Co


