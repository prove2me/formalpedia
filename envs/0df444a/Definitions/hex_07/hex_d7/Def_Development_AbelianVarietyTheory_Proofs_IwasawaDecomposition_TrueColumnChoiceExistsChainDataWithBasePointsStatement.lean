-- Prove2me | Definitions.hex_07.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnChoiceExistsChainDataWithBasePointsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnChoiceExistsChainDataWithBasePointsStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T08:11:48.281485+00:00
-- url     : https://prove2.me/theorems/07d73da8-2f91-57de-bf4c-4c7859d290a1
-- title:
--   True Column Choice Exists Chain Data With Base Points Statement
-- statement:
--   Definitions and structural lemmas for True Column Choice Exists Chain Data With Base Points Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TrueColumnChoiceExistsChainDataWithBasePointsStatement.lean

import Mathlib
import Definitions.hex_f4.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnChoiceExistsChainDataWithBasePoints
import Mathlib
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_97.hex_b8.Def_Formalism_LocalToGlobal_HilbertRowConditions_TiedEMt
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f8.hex_7d.Thm_PI_QnHermHaar_starE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar


