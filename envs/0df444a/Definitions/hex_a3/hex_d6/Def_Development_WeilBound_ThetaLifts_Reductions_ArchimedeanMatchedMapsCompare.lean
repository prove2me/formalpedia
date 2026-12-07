-- Prove2me | Definitions.hex_a3.hex_d6.Def_Development_WeilBound_ThetaLifts_Reductions_ArchimedeanMatchedMapsCompare
-- name    : Development_WeilBound_ThetaLifts_Reductions_ArchimedeanMatchedMapsCompare
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:38:54.631225+00:00
-- url     : https://prove2.me/theorems/a3d65ffd-853f-5a3a-87dc-fcdc6c845cd4
-- title:
--   Archimedean Matched Maps Compare
-- statement:
--   Definitions and structural lemmas for Archimedean Matched Maps Compare, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/ArchimedeanMatchedMapsCompare.lean

import Definitions.hex_d7.hex_8f.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_RealTrans
import Definitions.hex_f4.hex_b1.Def_Development_WeilBound_ThetaLifts_Reductions_JoinDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKG
open scoped Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
end PositivityTheory.ThKF
end


