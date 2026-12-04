-- Prove2me | Definitions.hex_a9.hex_d7.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviEx
-- name    : Development_WeilBound_ThetaLifts_TowerModels_LeviEx
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T21:57:58.511658+00:00
-- url     : https://prove2.me/theorems/a9d7c8e5-d279-52d6-8d77-73c9f1abc500
-- title:
--   Levi Ex
-- statement:
--   Definitions and structural lemmas for Levi Ex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/LeviEx.lean

import Definitions.hex_68.hex_ad.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneHerm
import Definitions.hex_64.hex_4b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_PlaneRemovalConfiguration
import Definitions.hex_41.hex_40.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PolDense
import Definitions.hex_ca.hex_6a.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviAd
import Definitions.hex_30.hex_41.Def_Development_WeilBound_ThetaLifts_TowerModels_ExistsRefl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKG.Tow
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
namespace Levi
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {B : Base F E} {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H : Plane E d d₁} {i₀ i₁ r s : ℕ}
end Levi
open Levi
end PositivityTheory.ThKG.Tow
end


