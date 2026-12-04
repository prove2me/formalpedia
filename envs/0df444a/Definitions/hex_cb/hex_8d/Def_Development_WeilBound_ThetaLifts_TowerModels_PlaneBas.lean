-- Prove2me | Definitions.hex_cb.hex_8d.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneBas
-- name    : Development_WeilBound_ThetaLifts_TowerModels_PlaneBas
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T16:48:53.413203+00:00
-- url     : https://prove2.me/theorems/cb8d8685-ae4b-5f6c-bac9-1fac1a94cfe4
-- title:
--   Plane Bas
-- statement:
--   Definitions and structural lemmas for Plane Bas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/PlaneBas.lean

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
variable {v : Pl F} (τ : E →ₐ[F] Fv F v)
end PositivityTheory.ThKG.Tow.Pln
end


