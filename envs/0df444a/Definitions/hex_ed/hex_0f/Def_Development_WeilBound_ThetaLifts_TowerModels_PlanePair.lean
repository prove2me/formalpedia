-- Prove2me | Definitions.hex_ed.hex_0f.Def_Development_WeilBound_ThetaLifts_TowerModels_PlanePair
-- name    : Development_WeilBound_ThetaLifts_TowerModels_PlanePair
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T23:42:43.986431+00:00
-- url     : https://prove2.me/theorems/ed0fce7d-0d88-5bb0-a7c8-e8c3606ca7fc
-- title:
--   Plane Pair
-- statement:
--   Definitions and structural lemmas for Plane Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/PlanePair.lean

import Definitions.hex_1f.hex_db.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneLat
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


