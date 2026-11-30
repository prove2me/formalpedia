-- Prove2me | Definitions.hex_b1.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_RemainingWeightVectorCount
-- name    : Formalism_SharpRestriction_GrowthBounds_ScaleEdges_RemainingWeightVectorCount
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T13:46:47.503071+00:00
-- url     : https://prove2.me/theorems/b1f848ac-74a4-56d0-a0ae-7dcd2760838a
-- title:
--   Remaining Weight Vector Count
-- statement:
--   Definitions and structural lemmas for Remaining Weight Vector Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/RemainingWeightVectorCount.lean

import Definitions.hex_52.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_WeylDimShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.CountingSumsFrames
def remainingWeightVectorCount {n' m : ℕ} (TT : Finset (Fin n')) (lam0 : Fin n' → Fin (m + 1) → ℤ) : ℚ :=
  (∏ t ∈ TT, weylDim m (fun i : Fin m => lam0 t i.succ)) * ∏ s ∈ TTᶜ, weylDim (m + 1) (lam0 s)
end Formalism.MainNotions.Pf14


