-- Prove2me | Definitions.hex_03.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRowPlacementFiniteElementMatchesLevels
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRowPlacementFiniteElementMatchesLevels
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-09T00:27:00.270144+00:00
-- url     : https://prove2.me/theorems/03e88b59-deb0-5f41-939b-81b557889f1b
-- title:
--   Exists Row Placement Finite Element Matches Levels
-- statement:
--   Definitions and structural lemmas for Exists Row Placement Finite Element Matches Levels, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRowPlacementFiniteElementMatchesLevels.lean

import Mathlib
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_1a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteElementConjRowLevelCharacterStatement
import Definitions.hex_53.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodRowsCompareByLevelMatchingEvaluationStatement
import Definitions.hex_58.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowLevelMatchAtOfLevelConjugationStatement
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory
end GlobalTheory


