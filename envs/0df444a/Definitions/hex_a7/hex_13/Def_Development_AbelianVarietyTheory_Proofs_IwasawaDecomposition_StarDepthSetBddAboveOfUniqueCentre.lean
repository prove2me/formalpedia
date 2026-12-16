-- Prove2me | Definitions.hex_a7.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthSetBddAboveOfUniqueCentre
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthSetBddAboveOfUniqueCentre
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:43:04.343168+00:00
-- url     : https://prove2.me/theorems/a71301f3-1397-5e7f-ba9a-90c5121f27f5
-- title:
--   Star Depth Set Bdd Above Of Unique Centre
-- statement:
--   Definitions and structural lemmas for Star Depth Set Bdd Above Of Unique Centre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StarDepthSetBddAboveOfUniqueCentre.lean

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
namespace DepthBdd
variable {O : Type} [CommRing O] {bar : O → O} {φ : InvFun O} {X : Type} [AddCommGroup X] [Module O X]
  [Module.Finite O X] {m m' : ℕ}
end DepthBdd
end GlobalTheory.PolFan
namespace GlobalTheory.PolFan
end GlobalTheory.PolFan


