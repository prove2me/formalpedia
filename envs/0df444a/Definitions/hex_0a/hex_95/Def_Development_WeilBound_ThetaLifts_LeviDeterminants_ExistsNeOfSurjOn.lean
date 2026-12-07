-- Prove2me | Definitions.hex_0a.hex_95.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ExistsNeOfSurjOn
-- name    : Development_WeilBound_ThetaLifts_LeviDeterminants_ExistsNeOfSurjOn
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:21:59.152071+00:00
-- url     : https://prove2.me/theorems/0a957d22-9228-5c01-b638-d2f4bdf1baf9
-- title:
--   Exists Ne Of Surj On
-- statement:
--   Definitions and structural lemmas for Exists Ne Of Surj On, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/ExistsNeOfSurjOn.lean

import Definitions.hex_b2.hex_20.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EqZeroOfTheta
import Definitions.hex_20.hex_21.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MCSpan
import Definitions.hex_92.hex_de.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_RealSt
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_28.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzNeZeroAtOriginStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
namespace PositivityTheory.ThKF0
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
end PositivityTheory.ThKF0
end


