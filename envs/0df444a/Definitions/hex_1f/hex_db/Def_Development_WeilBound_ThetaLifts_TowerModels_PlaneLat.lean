-- Prove2me | Definitions.hex_1f.hex_db.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneLat
-- name    : Development_WeilBound_ThetaLifts_TowerModels_PlaneLat
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T17:06:40.375289+00:00
-- url     : https://prove2.me/theorems/1fdb4fe6-bd8d-5b17-a7c5-8228a532afa0
-- title:
--   Plane Lat
-- statement:
--   Definitions and structural lemmas for Plane Lat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/PlaneLat.lean

import Definitions.hex_b5.hex_05.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKG.Tow.Pln
open scoped TensorProduct Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end PositivityTheory.ThKG.Tow.Pln
end


