-- Prove2me | Definitions.hex_2a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjugateVectorCentralTwist
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjugateVectorCentralTwist
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T03:17:32.193664+00:00
-- url     : https://prove2.me/theorems/2a493030-7c93-51f2-ab61-c6da1c709f9c
-- title:
--   Conjugate Vector Central Twist
-- statement:
--   Definitions and structural lemmas for Conjugate Vector Central Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ConjugateVectorCentralTwist.lean

import Definitions.hex_97.hex_73.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PairForm
import Definitions.hex_e2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TranslatedEvaluationRowsConjLinearBijectionStatement
import Definitions.hex_ff.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BottomHypothesisMatchingCentralStatement
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_86.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmSOwn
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
open scoped InnerProductSpace TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.DivisionValues Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField IsDedekindDomain
open Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowDict Formalism.L2.SG.PoincareInHH.PoincareSetting
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.MiS GlobalTheory.Core.Mi
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.MiTop
namespace GlobalTheory.MiTop
end GlobalTheory.MiTop


