-- Prove2me | Definitions.hex_f9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalRStarDepthLeOfCentreBound
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalRStarDepthLeOfCentreBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:40:51.454212+00:00
-- url     : https://prove2.me/theorems/f9a6c063-f4f5-5dcf-9dce-cf8ccd8049dc
-- title:
--   Eval RStar Depth Le Of Centre Bound
-- statement:
--   Definitions and structural lemmas for Eval RStar Depth Le Of Centre Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EvalRStarDepthLeOfCentreBound.lean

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
namespace StarUpper
variable {O : Type} [CommRing O] {bar : O → O} {φ : InvFun O} {X : Type} [AddCommGroup X] [Module O X]
  [Module.Finite O X] {m m' : ℕ}
end StarUpper
end GlobalTheory.PolFan


