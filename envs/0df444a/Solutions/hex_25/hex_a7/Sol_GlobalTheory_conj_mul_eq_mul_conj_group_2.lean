-- Prove2me | solution 2 for GlobalTheory.conj_mul_eq_mul_conj_group
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:35:20.335285+00:00
-- url     : https://prove2.me/submissions/81ac3509-2cec-499e-b5eb-1629640c57f1

import Mathlib
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_8f.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugateMaximalCompactMemParahoricLevelStatement
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodAtReductionConjugatedUnitaryElementStatement
import Definitions.hex_3e.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SurjectiveReductionOntoFiniteLevelGroupStatement
import Definitions.hex_8b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ReductionConjugatedUnitaryElementEqOneIffStatement
import Definitions.hex_f1.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RightTranslateCompactLiftActsByReductionStatement
import Definitions.hex_c7.hex_20.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowLevelMatchAtOfLevelConjugation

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
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {H : Type} [Group H] (t a b : H) : t⁻¹ * (a * b) * t = (t⁻¹ * a * t) * (t⁻¹ * b * t) := by
  group
end GlobalTheory
