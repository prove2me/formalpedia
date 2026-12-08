-- Prove2me | Definitions.hex_de.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjRowEqTranslatedEvaluationCuspFormMapStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjRowEqTranslatedEvaluationCuspFormMapStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-08T04:10:44.063362+00:00
-- url     : https://prove2.me/theorems/de2ecab1-163a-5bed-ae14-ab937f195a4f
-- title:
--   Conj Row Eq Translated Evaluation Cusp Form Map Statement
-- statement:
--   Definitions and structural lemmas for Conj Row Eq Translated Evaluation Cusp Form Map Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConjRowEqTranslatedEvaluationCuspFormMapStatement.lean

import Mathlib
import Definitions.hex_3d.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjRowEqTranslatedEvaluationCuspFormMap
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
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


