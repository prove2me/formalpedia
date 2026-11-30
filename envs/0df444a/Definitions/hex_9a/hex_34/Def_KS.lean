-- Prove2me | Definitions.hex_9a.hex_34.Def_KS
-- name    : KS
-- status  : Definition
-- author  : @LG
-- created : 2026-11-27T21:59:33.726619+00:00
-- url     : https://prove2.me/theorems/9a348716-b8bd-45a0-bf87-884a811a7eef
-- title:
--   The Kolakoski self-describing sequence: runs over 1s and 2s, run-length encoding, uniqueness of the fixed point, and the initial segment 1, 2, 2, 1, 1, 2, ...
-- statement:
--   The Kolakoski sequence (OEIS A000002) - the self-describing sequence of 1s and 2s.  runLength a i is the length of the maximal run of equal values starting at position i (the least j with a (i + j) not equal to a i); nthRunStart a n enumerates the run starts cumulatively, since 'a(n) is length of n-th run'.  IsKolakoski a says: every value is 1 or 2, the start is a 0 = 1 ('a(1) = 1' in the 1-indexed OEIS), and the run-length encoding equals the sequence: for all n, runLength a (nthRunStart a n) = a n - 'This is a fractal sequence: replace each run with its length and recover the original sequence.'  onesCount a n and twosCount a n count 1s and 2s among the first n values ('It is an unsolved problem to show that the density of 1's is equal to 1/2').  kFirst is the OEIS-listed prefix 1, 2, 2, 1, 1, 2, 1, 2, 2, 1, 2, 2, 1, 1, 2, 1, 1, 2, 2, 1.
-- source:
--   OEIS A000002 (Kolakoski sequence), https://oeis.org/A000002 (source of the quoted statements, reproduced verbatim in the definition file)

import Mathlib

/-!
The Kolakoski sequence (OEIS A000002) — the self-describing sequence of 1s and 2s,
formalized as the fixed point of run-length encoding, with the initial segment, the
six triples, and Cloitre's identity.

Source: OEIS A000002, https://oeis.org/A000002 (internal format).  Exact source
statements:

%N: "Kolakoski sequence: a(n) is length of n-th run; a(1) = 1; sequence consists just
of 1's and 2's."

%S: "1,2,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,2,
1,1,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2"

"It is an unsolved problem to show that the density of 1's is equal to 1/2."  "A weaker
problem is to construct a combinatorial bijection between the set of positions of 1's
and the set of positions of 2's."  (Gus Wiseman)

Bounds on the density: Kupin and Rowland "use a method of Goulden and Jackson to bound
freq_1(K), the limiting frequency of 1 in the Kolakoski word K.  We prove that
|freq_1(K) - 1/2| <= 17/762, assuming the limit exists and establish the semirigorous
bound |freq_1(K) - 1/2| <= 1/46."

Structure: "The sequence is cubefree and all square subwords have lengths which are one
of 2, 4, 6, 18 and 54 (see A294447) [Carpi, 1994]."  "There are only 6 triples that
appear in the sequence (112, 121, 122, 211, 212 and 221)" (Hervé), and "The sequence does
not contain words of the form ababa, because this would imply the impossible 111 (1 b,
1 a, 1 b) somewhere before."  "This is a fractal sequence: replace each run with its
length and recover the original sequence."  (Kerry Mitchell)

Cloitre's formulas: "These two formulas define completely the sequence: a(1)=1, a(2)=2,
a(a(1) + a(2) + ... + a(k)) = (3 + (-1)^k)/2 and a(a(1) + a(2) + ... + a(k) + 1) =
(3 - (-1)^k)/2."  And: "a(n+2)*a(n+1)*a(n)/2 = a(n+2) + a(n+1) + a(n) - 3 (this formula
doesn't define the sequence, it is just a consequence of the definition)."

Keywords: "nonn,core,easy,nice"; offset "%O 1,2".

Scope (disclosed): the framework formalizes runs of a 1s-and-2s sequence (run starts
and run lengths), the self-description property (the run-length encoding of the sequence
equals the sequence itself) with the starting value a 0 = 1, the induced uniqueness of
the fixed point, the counting functions for 1s and 2s (the data of the density problem),
the six-triple restriction, Cloitre's identity, and the forcing of the OEIS-listed
initial segment.  Indexing note: the OEIS is 1-indexed ("a(1) = 1"); the framework is
0-indexed (a 0 = 1).  Out of scope: the density of 1s ("It is an unsolved problem to
show that the density of 1's is equal to 1/2") and its bounds (Kupin-Rowland's
|freq_1(K) - 1/2| <= 17/762 and the semirigorous 1/46), the combinatorial bijection
between the positions of 1s and 2s, the cubefree property and the square-subword
lengths 2, 4, 6, 18, 54 (Carpi), the ababa-free property and the Hervé 9-tuplet count of
1s, the Fedou-Fici recurrence via A156253, the Cloitre defining formulas involving
(-1)^k, and Gec's 2024 conjectural recurrences.
-/

namespace KS

open Classical in
/-- The length of the run of equal values starting at position i: the least j with
a (i + j) ≠ a i (0 if the run never ends — which never happens for a Kolakoski
sequence, where runs have length 1 or 2). -/
noncomputable def runLength (a : ℕ → ℕ) (i : ℕ) : ℕ :=
  if h : ∃ j, a (i + j) ≠ a i then Nat.find h else 0

open Classical in
/-- The starting position of the n-th run: "a(n) is length of n-th run" — run starts
advance by the run lengths. -/
noncomputable def nthRunStart (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => nthRunStart a n + runLength a (nthRunStart a n)

/-- The starting value, 0-indexed: "a(1) = 1" in the 1-indexed OEIS is a 0 = 1 here,
and the sequence "consists just of 1's and 2's". -/
def IsKolakoski (a : ℕ → ℕ) : Prop :=
  (∀ n, a n = 1 ∨ a n = 2) ∧ a 0 = 1 ∧
  ∀ n, runLength a (nthRunStart a n) = a n

/-- The number of 1s among the first n values — the data of the density problem: "It is
an unsolved problem to show that the density of 1's is equal to 1/2." -/
def onesCount (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun i => a i = 1)).card

/-- The number of 2s among the first n values — the companion data: "A weaker problem
is to construct a combinatorial bijection between the set of positions of 1's and the
set of positions of 2's." -/
def twosCount (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun i => a i = 2)).card

/-- The OEIS-listed initial segment (0-indexed): "1,2,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,
2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,1,..." — the first twenty terms of A000002. -/
def kFirst : List ℕ := [1, 2, 2, 1, 1, 2, 1, 2, 2, 1, 2, 2, 1, 1, 2, 1, 1, 2, 2, 1]

end KS


