-- Prove2me | Definitions.hex_58.hex_b3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwpdivTate
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_TwpdivTate
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T09:08:53.479325+00:00
-- url     : https://prove2.me/theorems/58b38693-2ff1-402f-9227-037751b47b01
-- title:
--   Twpdiv Tate
-- statement:
--   Definitions and structural lemmas for Twpdiv Tate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/TwpdivTate.lean

import Mathlib
import Definitions.hex_5e.hex_1f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PairingExtends
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.HtPt.Twpdiv
open TensorProduct GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup WithConv
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] {G : PDivGroup p O}
def lvl (G : PDivGroup p O) (n : ℕ) : G.Tate →+ Additive (WithConv (G.A n →ₐ[O] O)) where
  toFun x := Additive.ofMul (x.conv n)
  map_zero' := rfl
  map_add' _ _ := rfl
end PositivityTheory.HtPt.Twpdiv


