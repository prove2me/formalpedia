-- Prove2me | Definitions.hex_d7.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemStarDepthSetThroughRadicalFreePresentation
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemStarDepthSetThroughRadicalFreePresentation
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:41:04.863649+00:00
-- url     : https://prove2.me/theorems/d7693138-2ec9-5393-a4ed-d74859daee62
-- title:
--   Mem Star Depth Set Through Radical Free Presentation
-- statement:
--   Definitions and structural lemmas for Mem Star Depth Set Through Radical Free Presentation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemStarDepthSetThroughRadicalFreePresentation.lean

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
namespace GlobalTheory.PolFan
section RadicalFree
variable {X : Type} [AddCommGroup X] {m : ℕ} {γ : Fin m → LinearMap.BilinForm ℤ X}
end RadicalFree
section Depth
variable {O : Type} [CommRing O] {bar : O → O} {ψ w : InvFun O}
end Depth
end GlobalTheory.PolFan


