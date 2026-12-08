-- Prove2me | Definitions.hex_61.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowestVectorEvaluationIdentifiesLevelRowsConj
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowestVectorEvaluationIdentifiesLevelRowsConj
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T02:40:50.619934+00:00
-- url     : https://prove2.me/theorems/61ad7632-795e-584b-88e0-14e785f03999
-- title:
--   Lowest Vector Evaluation Identifies Level Rows Conj
-- statement:
--   Definitions and structural lemmas for Lowest Vector Evaluation Identifies Level Rows Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LowestVectorEvaluationIdentifiesLevelRowsConj.lean

import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_40.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqUniqueOfClassification_2cc76c1c64bb9e36
import Definitions.hex_c0.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteLevelAdelicSubset
import Definitions.hex_ce.hex_78.Def_Formalism_LocalToGlobal_IndefiniteReal_SquareIntegrableTransfer
import Definitions.hex_95.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContragredientModelConjDiscreteSeriesOfGapStatement
import Definitions.hex_15.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TranslatedEvaluationSquareIntegrableNormAllRowsStatement
import Definitions.hex_1d.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjTranslatedLevelRowEvaluationMemAllRowsStatement
import Definitions.hex_24.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRowLevelTranslatedEvaluationOfConjRowStatement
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Mem.SRe
end GlobalTheory.Mem.SRe


