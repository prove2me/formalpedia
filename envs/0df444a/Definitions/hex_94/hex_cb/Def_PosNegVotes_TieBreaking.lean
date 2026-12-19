-- Prove2me | Definitions.hex_94.hex_cb.Def_PosNegVotes_TieBreaking
-- name    : PosNegVotes_TieBreaking
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:35:41.603117+00:00
-- url     : https://prove2.me/theorems/94cbde14-fb68-5bc0-a395-c70a09468dbb
-- title:
--   The tie-broken PAV and Phragmén rules of the proof of Proposition 6
-- statement:
--   With the candidates linearly ordered:
--   - committees are compared **lexicographically** by the increasingly sorted lists of their members, and $W$ is the **lexicographic PAV outcome** if it is a PAV outcome that is lexicographically first among all PAV outcomes;
--   - **Phragmén's rule with the tie-breaking of Proposition 6**: a run of Phragmén's rule for positive and negative votes in which every purchase is the first, in the following priority, among the items affordable at that moment: veto actions (negative candidates $\neg c$) before selection actions (positive candidates); within each kind, by candidate order.
-- source:
--   Kraiczy, Papasotiropoulos, Pierczyński, Skowron, Proportional Committee Elections with Positive and Negative Votes, arXiv:2503.01985v2, proof of Proposition 6, Appendix A.2, PDF p. 25

import Mathlib
import Definitions.hex_50.hex_cb.Def_PosNegVotes_PAV
import Definitions.hex_e4.hex_73.Def_PosNegVotes_Phragmen

namespace PosNegVotes

namespace Election

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [LinearOrder C]
variable (E : Election V C)

/-- Lexicographic comparison of committees: the increasingly sorted lists of their members are
compared lexicographically (the tie-breaking "lexicographically" of the proof of Proposition 6,
PDF p. 25, with candidates ordered `a < b < c`). -/
def LexLE (W W' : Finset C) : Prop := W.sort (· ≤ ·) ≤ W'.sort (· ≤ ·)

/-- PAV with lexicographic tie-breaking (proof of Proposition 6, PDF p. 25): `W` is the
lexicographically first PAV outcome. -/
def IsPAVLexOutcome (W : Finset C) : Prop :=
  E.IsPAVOutcome W ∧ ∀ W', E.IsPAVOutcome W' → LexLE W W'

/-- Priority of the items of `C ∪ ¬C` for the tie-breaking of the proof of Proposition 6
(PDF p. 25): veto actions (negative candidates `¬c`) come before selection actions (positive
candidates), and items of the same kind are ordered lexicographically by their candidate. -/
def TBPrecedes : C ⊕ C → C ⊕ C → Prop
  | .inr c, .inr d => c ≤ d
  | .inr _, .inl _ => True
  | .inl _, .inr _ => False
  | .inl c, .inl d => c ≤ d

/-- Phragmén's rule for positive and negative votes with the tie-breaking of the proof of
Proposition 6 (PDF p. 25): (i) at equal times veto actions are executed before selection
actions, (ii) remaining ties are broken lexicographically. `W` is the committee of a run in
which every purchase is the `TBPrecedes`-first item among those affordable at that moment. -/
def IsPhragmenTBOutcome (W : Finset C) : Prop :=
  ∃ (r : ℕ) (x : ℕ → C ⊕ C) (t : ℕ → ℝ),
    IsPurchaseRun E.posNegHolders (fun _ => 1) id E.phragmenAvail r x t ∧
      (∀ j < r, ∀ y, E.phragmenAvail (bought x j) y →
        money E.posNegHolders id x t y (t j) j = 1 → TBPrecedes (x j) y) ∧
      W = (bought x r).toLeft

end Election

end PosNegVotes


