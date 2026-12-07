-- Prove2me | Definitions.hex_fe.hex_4b.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_FrOfFrame
-- name    : Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_FrOfFrame
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:27:54.79112+00:00
-- url     : https://prove2.me/theorems/fe4b8166-50fe-56f0-bacd-7d50141e6a76
-- title:
--   Fr Of Frame
-- statement:
--   Definitions and structural lemmas for Fr Of Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/CharacterAdmissibility/FrOfFrame.lean

import Definitions.hex_7f.hex_c1.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_DoublingGramFromBlocks
import Definitions.hex_60.hex_93.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_AdelicCoordinatesEvalZeroFormMemAdmissible
import Definitions.hex_0e.hex_41.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_SchrodingerApplyZeroOfFst
import Definitions.hex_0b.hex_81.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvFrame
import Definitions.hex_a5.hex_90.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PlaneC
import Definitions.hex_20.hex_21.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MCSpan
import Definitions.hex_e7.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerTransitive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
namespace PositivityTheory.ThKF0.Chr
open PositivityTheory.Mix.Adapt Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {B : Base F E}
end PositivityTheory.ThKF0.Chr


