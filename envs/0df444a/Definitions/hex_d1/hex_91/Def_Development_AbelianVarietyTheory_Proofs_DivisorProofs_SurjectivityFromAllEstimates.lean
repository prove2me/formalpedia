-- Prove2me | Definitions.hex_d1.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectivityFromAllEstimates
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectivityFromAllEstimates
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T16:29:53.355166+00:00
-- url     : https://prove2.me/theorems/d191de5e-9e01-5016-b060-ddfa336a6457
-- title:
--   Surjectivity From All Estimates
-- statement:
--   Definitions and structural lemmas for Surjectivity From All Estimates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SurjectivityFromAllEstimates.lean

import Mathlib
import Definitions.hex_f0.hex_a9.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SingleIndexPlacesAreTwisted
import Definitions.hex_3f.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsRec
import Definitions.hex_04.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubOrthProjPerpMem
import Definitions.hex_bd.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodLiftOntoOfBase
import Definitions.hex_29.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnOfOnWithCanonical
import Definitions.hex_21.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnClausesWithErrorOfSplitPartStatement
import Definitions.hex_ef.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondLinkOfWeightRowsStatement
import Definitions.hex_6f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedPlacesBoundChainTwoRunChainStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.IndefR.FWT
open GlobalTheory.BigTop GlobalTheory.BigOn
set_option autoImplicit false
noncomputable section
open GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies
namespace GlobalTheory.BigOn.OntoPath
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.BigOn.OntoPath
end


