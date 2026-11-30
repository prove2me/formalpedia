-- Prove2me | Definitions.hex_03.hex_28.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_EmbeddedFrames_PfD
-- name    : Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_EmbeddedFrames_PfD
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:15:43.03338+00:00
-- url     : https://prove2.me/theorems/0328f625-2236-5d8c-a44a-4065699796bc
-- title:
--   Pf D
-- statement:
--   Definitions and structural lemmas for Pf D, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/EmbeddedFrames/PfD.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace PositivityTheory.RgHe.Frame
variable {m : ℕ}
def pfR (d : Fin (m + 1) → ℝ) (d' : Fin m → ℝ) (j : Fin m) : ℝ :=
  (∏ i, (d' j - d i)) / ∏ k ∈ univ.erase j, (d' j - d' k)
def pfX (d : Fin (m + 1) → ℝ) (d' : Fin m → ℝ) : ℝ := ∑ i, d i - ∑ j, d' j
def above (d : Fin (m + 1) → ℝ) (d' : Fin m → ℝ) (r : ℝ) : ℕ :=
  (univ.filter fun x : Fin (m + 1) ⊕ Fin m => r < Sum.elim d d' x).card
def pfD (d : Fin (m + 1) → ℝ) (d' : Fin m → ℝ) (i : Fin (m + 1)) : ℝ :=
  (∏ k ∈ univ.erase i, (d i - d k)) / ∏ j, (d i - d' j)
end PositivityTheory.RgHe.Frame


