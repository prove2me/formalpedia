-- Prove2me | Definitions.hex_28.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_FramesOf
-- name    : Formalism_SharpRestriction_GrowthBounds_ScaleEdges_FramesOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T07:48:54.890661+00:00
-- url     : https://prove2.me/theorems/28822236-6e1f-440b-8916-36536a062ace
-- title:
--   Frames Of
-- statement:
--   Definitions and structural lemmas for Frames Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/FramesOf.lean

import Definitions.hex_b5.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ManyEdges
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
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
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
def FramesOK {n' r : ℕ} [NeZero n'] (TT : Finset (Fin n')) (L₁ L₂ N₁ G' : ℕ) (F : Frames n' r) : Prop :=
  F.TT = TT ∧ F.Valid L₁ N₁ ∧ (∀ j : ℤ, F.fr j (r - 1) - F.fr (j - 1) 0 < G') ∧
    (∀ j : ℤ, ∀ x ∈ F.LLset j, (((F.LLset j).filter (· ≤ x)).card ≤ r ∨
        (F.LLset j).card < ((F.LLset j).filter (· ≤ x)).card + r) → F.GapGt L₂ j x) ∧
    (∀ j : ℤ, F.GapGt L₂ j (F.fr j 0))
end Formalism.MainNotions.Pf14


