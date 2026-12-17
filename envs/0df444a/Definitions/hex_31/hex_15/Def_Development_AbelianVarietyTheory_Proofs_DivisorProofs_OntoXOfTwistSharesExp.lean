-- Prove2me | Definitions.hex_31.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OntoXOfTwistSharesExp
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OntoXOfTwistSharesExp
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:24:22.765264+00:00
-- url     : https://prove2.me/theorems/3115ae6e-98f6-58c2-a316-d3c582a69fe4
-- title:
--   Onto XOf Twist Shares Exp
-- statement:
--   Definitions and structural lemmas for Onto XOf Twist Shares Exp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OntoXOfTwistSharesExp.lean

import Mathlib
import Definitions.hex_f0.hex_a9.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SingleIndexPlacesAreTwisted
import Definitions.hex_ca.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OnWithOfIsEmpty
import Definitions.hex_f5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectivityFromAllEstimatesStatement
import Definitions.hex_c2.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RunsEstimateStatementStatement
import Definitions.hex_2a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalEstimateStatementStatement
import Definitions.hex_9a.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricFromPageEstimateStatement
import Definitions.hex_1b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankAtPlacesFromComparisonStatement
import Definitions.hex_7e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximumEstimateStatementStatement
import Definitions.hex_3b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparisonOffTypePlacesStatement
import Definitions.hex_e5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PageEstimateStatementStatement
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
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.IndefR.FWT
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies
namespace GlobalTheory.BigOn
end GlobalTheory.BigOn


