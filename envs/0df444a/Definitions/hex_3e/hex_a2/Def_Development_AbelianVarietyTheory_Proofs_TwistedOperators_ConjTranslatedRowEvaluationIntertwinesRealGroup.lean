-- Prove2me | Definitions.hex_3e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjTranslatedRowEvaluationIntertwinesRealGroup
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjTranslatedRowEvaluationIntertwinesRealGroup
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:17:16.866563+00:00
-- url     : https://prove2.me/theorems/3ea21724-c418-532d-adf0-5e85c280cab8
-- title:
--   Conj Translated Row Evaluation Intertwines Real Group
-- statement:
--   Definitions and structural lemmas for Conj Translated Row Evaluation Intertwines Real Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConjTranslatedRowEvaluationIntertwinesRealGroup.lean

import Mathlib
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_65.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TensTInner
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicIdentificationRespectsRealFinite
import Definitions.hex_0d.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslatedRowEvaluationSquareIntegrableNorm
import Definitions.hex_49.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightRegularRepUnitaryStronglyContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowEvalHH
end GlobalTheory.RowEvalHH
namespace GlobalTheory.RowEvalHH
end GlobalTheory.RowEvalHH


