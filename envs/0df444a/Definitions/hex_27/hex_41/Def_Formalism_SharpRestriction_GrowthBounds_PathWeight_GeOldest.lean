-- Prove2me | Definitions.hex_27.hex_41.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeOldest
-- name    : Formalism_SharpRestriction_GrowthBounds_PathWeight_GeOldest
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T08:43:20.536142+00:00
-- url     : https://prove2.me/theorems/27413715-dd3d-4017-9b94-ad8d8b10e770
-- title:
--   Ge Oldest
-- statement:
--   Definitions and structural lemmas for Ge Oldest, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/GeOldest.lean

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Classical
namespace Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
section Count
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r)
def geN (x y : ℤ) : ℕ := ((Finset.Ioo y x).filter fun t => posOf n' t ∈ F.TT ∧ Even t).card
end Count
end Formalism.MainNotions.G.symbolGeneratorData


