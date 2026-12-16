-- Prove2me | Definitions.hex_d9.hex_2d.Def_B3Overlap
-- name    : B3Overlap
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T12:33:41.078512+00:00
-- url     : https://prove2.me/theorems/d92db87d-ea8d-51ea-a31c-562f1bf518a1
-- title:
--   Largest overlap of a set with the translates of another
-- statement:
--   `B3Overlap.MaxOverlap A B k` says that $k = \max_{t \in \mathbb{Z}} |B \cap (A + t)|$: some translate of $A$ contains exactly $k$ points of $B$, and none contains more.
--
--   Source: Rasmus Østergaard, with assistance from ChatGPT, *When is the overlap bound sharp?* (2026). We found no prior statement of these results in the literature; the arguments are elementary, so a folklore version may exist. Follow-up to the B3Rigidity results on Prove2Me: [`B3Rigidity.rigidity`](https://prove2.me/theorems/55d6c1aa-af87-569f-a342-521b2d9c1b97) and [`B3Rigidity.sharp`](https://prove2.me/theorems/596a061c-bbc9-5bf6-82dc-3d3b592888e5); the B3 condition is the same definition, `B3Rigidity.IsB3`.
-- source:
--   Rasmus Østergaard (with assistance from ChatGPT), When is the overlap bound sharp? Translate overlap for B3 sets, 2026

import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Ring

open Finset Pointwise

namespace B3Overlap

/-- The maximum is realized, and every shift has overlap at most k. -/
def MaxOverlap (A B : Finset ℤ) (k : ℕ) : Prop :=
  (∃ t : ℤ, #(B ∩ (A + {t})) = k) ∧ ∀ t : ℤ, #(B ∩ (A + {t})) ≤ k

end B3Overlap


