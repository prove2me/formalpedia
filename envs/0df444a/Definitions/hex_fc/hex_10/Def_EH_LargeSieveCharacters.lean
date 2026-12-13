-- Prove2me | Definitions.hex_fc.hex_10.Def_EH_LargeSieveCharacters
-- name    : EH_LargeSieveCharacters
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T11:15:38.826213+00:00
-- url     : https://prove2.me/theorems/fc1086f3-5885-5e3f-adc2-c2666f587eb4
-- title:
--   Farey fractions for the large sieve
-- statement:
--   Defines the set of pairs $(q, b)$ with $1 \le q \le Q$, $0 \le b < q$ and $(b, q) = 1$ (`fareyIndex`), and the point $-b/q$ attached to such a pair (`fareyPoint`). These are the well-spaced points used to deduce the large sieve for characters.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LargeSieveCharacters.lean

import Mathlib
import Definitions.hex_20.hex_86.Def_EH_LargeSieve

open Finset

namespace ElliottHalberstam

/-- The pairs `(q, b)` with `1 ≤ q ≤ Q`, `0 ≤ b < q`, `(b, q) = 1`. -/
def fareyIndex (Q : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Icc 1 Q).sigma fun q ↦ {b ∈ range q | Nat.Coprime b q}

/-- The point `−b/q` attached to the pair `(q, b)`. -/
noncomputable def fareyPoint (p : Σ _ : ℕ, ℕ) : ℝ := -(p.2 : ℝ) / p.1

section zmod

variable {q : ℕ} [NeZero q]

end zmod

end ElliottHalberstam


