-- Prove2me | Definitions.hex_9a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellGeneratorOnRayOfLinIndepSubcell
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellGeneratorOnRayOfLinIndepSubcell
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:35:49.548222+00:00
-- url     : https://prove2.me/theorems/9acabdbf-6dc9-5e98-9e11-c88fd8402a27
-- title:
--   Cell Generator On Ray Of Lin Indep Subcell
-- statement:
--   Definitions and structural lemmas for Cell Generator On Ray Of Lin Indep Subcell, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CellGeneratorOnRayOfLinIndepSubcell.lean

import Mathlib
import Definitions.hex_b5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotIsPrimZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
namespace GlobalTheory.PolFan
namespace CellRay
variable {O : Type} [CommRing O] {bar : O → O} {φ : InvFun O} {X : Type} [AddCommGroup X] [Module O X]
  [Module.Finite O X] {m' : ℕ}
end CellRay
end GlobalTheory.PolFan


