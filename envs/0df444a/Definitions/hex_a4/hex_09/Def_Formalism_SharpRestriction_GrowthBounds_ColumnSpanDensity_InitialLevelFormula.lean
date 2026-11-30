-- Prove2me | Definitions.hex_a4.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_InitialLevelFormula
-- name    : Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_InitialLevelFormula
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:03:16.996514+00:00
-- url     : https://prove2.me/theorems/a4092d6e-5a88-5321-8054-aababb46072f
-- title:
--   Initial Level Formula
-- statement:
--   Definitions and structural lemmas for Initial Level Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/InitialLevelFormula.lean

import Definitions.hex_13.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FourDepthLtConductorOfBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
open Classical in

def RestOddTops : Prop :=
  ∀ (n' : ℕ) (TT : Finset (Fin n')), 2 ≤ numSeg TT → ∀ f : Fin n' → Fin n' → ℕ → ℝ,
    ∑ j : Fin (numSeg TT), ∑ i : Fin (segS TT j), f (segPos TT j i) (segStart TT j) ((segDists TT j).get i) =
      ∑ y ∈ TT.filter (fun y => ¬ IsTypeV y), f y (yPrev TT y) (dPrev TT y)
end Formalism.MainNotions.flipOneThree.Pf
end


