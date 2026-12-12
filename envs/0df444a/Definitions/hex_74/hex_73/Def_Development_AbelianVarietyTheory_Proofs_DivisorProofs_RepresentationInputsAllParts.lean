-- Prove2me | Definitions.hex_74.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentationInputsAllParts
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentationInputsAllParts
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:57:42.301363+00:00
-- url     : https://prove2.me/theorems/74735c4a-f7ce-5e73-adeb-b7f2d14ec0b0
-- title:
--   Representation Inputs All Parts
-- statement:
--   Definitions and structural lemmas for Representation Inputs All Parts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RepresentationInputsAllParts.lean

import Mathlib
import Definitions.hex_55.hex_51.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BaseRankDimension
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_93.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteScaleThetaEqualityStatement
import Definitions.hex_03.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteScaleThetaSumStatement
import Definitions.hex_4f.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteScaleThetaBoundRightStatement
import Definitions.hex_bb.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteScaleThetaIdentityStatement
import Definitions.hex_af.hex_6d.Def_Formalism_LocalRingCardinality_NFLeTwoMulTSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Fc GlobalTheory.Fc.Ind
namespace GlobalTheory.Fc.Ind
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.Fc.Ind
end


