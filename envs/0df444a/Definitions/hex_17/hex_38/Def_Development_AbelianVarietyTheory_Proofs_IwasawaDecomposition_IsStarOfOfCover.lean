-- Prove2me | Definitions.hex_17.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStarOfOfCover
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStarOfOfCover
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:40:24.382494+00:00
-- url     : https://prove2.me/theorems/173808b1-2040-5d25-8126-2fdc0ccce900
-- title:
--   Is Star Of Of Cover
-- statement:
--   Definitions and structural lemmas for Is Star Of Of Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsStarOfOfCover.lean

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_d2.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullLinInjective
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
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
namespace GlobalTheory.PolFan.StarCells
variable {O : Type} [CommRing O] {bar : O → O} {φ : InvFun O} {X : Type} [AddCommGroup X] [Module O X]
  [Module.Finite O X]
end GlobalTheory.PolFan.StarCells
namespace GlobalTheory.PolFan.StarCells
end GlobalTheory.PolFan.StarCells


