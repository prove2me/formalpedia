-- Prove2me | Definitions.hex_26.hex_7d.Def_PPADSIS_SubexpSIS_Pebbling
-- name    : PPADSIS_SubexpSIS_Pebbling
-- status  : Definition
-- author  : @arka
-- created : 2026-11-30T22:35:41.550892+00:00
-- url     : https://prove2.me/theorems/267dc211-7687-5e8d-855c-d17c88e34794
-- title:
--   Metered line from Bennett's reversible pebbling (RSVL to EOML)
-- statement:
--   The **metered line of the RSVL-to-EOML reduction**, built from Bennett's reversible pebbling. It is the combinatorial core behind Theorem 3.3 ([CHK+19a]): the instance map $\mathsf R_1$ turns a Relaxed Sink-of-Verifiable-Line instance into an End-of-Metered-Line instance whose vertices store at most $O(\log L)$ pebbles $(v,i)$, each accepted by the verifier.
--
--   **Abstract line.** Data: a successor $S:X\to X$, a verifier $V:X\times\mathbb N\to\{0,1\}$, a source $v_0\in X$, a target index $L$, a number of steps $T$ and a schedule $I:\mathbb N\to\mathcal P_{\mathrm{fin}}(\mathbb N)$ of pebbled index sets. A vertex is a pair $(k,c)$ of a step counter and a list $c$ of pebbles $(v,i)$. It is *valid* if $k\le T$, the indices of $c$ are exactly $I(k)$ in increasing order, and $V(v,i)=1$ for every pebble. On a valid vertex,
--   - the successor moves to step $k+1$ (for $k<T$): pebbles kept in $I(k+1)$ keep their value, and a new pebble at $i$ gets the value $S(v_{i-1})$ of its predecessor pebble;
--   - the predecessor moves to step $k-1$ (for $k>0$) in the same way;
--   - the meter is $k+1$.
--
--   Every other vertex is a self-loop with meter $0$. The source is the honest vertex $(0,[(v_0,0)])$, and `IsSol` is the End-of-Metered-Line solution predicate of Definition 3.2 (end of line, false source, or miscount).
--
--   **Bennett's schedule.** Moves toggle one index. `up a d` places a pebble at $a+2^d$ given one at $a$, by $\mathrm{up}(a,d+1)=\mathrm{up}(a,d)\,\mathrm{up}(a+2^d,d)\,\mathrm{up}(a,d)^{\mathrm{rev}}$; `sched 0 L` pebbles the leading power of two of $L$ and recurses on the rest. The line `bennett S V v0 L` runs this schedule from $\{0\}$, followed by one idle step.
-- source:
--   Arka Rai Choudhuri, PPAD Hardness from SIS, STOC 2027 submission (manuscript), Theorem 3.3 and the paragraph after it, p. 21 (citing Choudhuri, Hubáček, Kamath, Pietrzak, Rosen, Rothblum, STOC 2019); Definitions 3.1–3.2, pp. 20–21

import Mathlib

set_option autoImplicit false

namespace PPADSIS.SubexpSIS.Pebble

/-- Toggle index `j`. -/
def tog (t : Finset ℕ) (j : ℕ) : Finset ℕ := symmDiff t {j}
/-- Run a list of toggles. -/
def app (l : List ℕ) (s : Finset ℕ) : Finset ℕ := l.foldl tog s
/-- `up a d` adds a pebble at `a + 2^d`, given one at `a` and none beyond. -/
def up : ℕ → ℕ → List ℕ
  | a, 0 => [a + 1]
  | a, d + 1 => up a d ++ up (a + 2 ^ d) d ++ (up a d).reverse

/-- Bennett's schedule for an arbitrary length: pebble the leading power of two, then recurse on
the rest. -/
def sched (a L : ℕ) : List ℕ :=
  if h : L = 0 then [] else
    up a (Nat.log 2 L) ++ sched (a + 2 ^ Nat.log 2 L) (L - 2 ^ Nat.log 2 L)
termination_by L
decreasing_by have := Nat.pow_log_le_self 2 h; have := Nat.one_le_two_pow (n := Nat.log 2 L); omega

open Classical

/-- Data of the abstract line: an RSVL-like instance `(S, V, v0, L)` and a pebbling schedule
`I k ⊆ ℕ` for steps `k ≤ T`. -/
structure Data (X : Type) where
  S : X → X
  V : X → ℕ → Bool
  v0 : X
  L : ℕ
  T : ℕ
  I : ℕ → Finset ℕ

variable {X : Type} (D : Data X)

/-- Value stored at index `i` of a configuration (default `v0`). -/
def lookup (x₀ : X) (c : List (X × ℕ)) (i : ℕ) : X :=
  ((c.find? (fun p => p.2 = i)).map Prod.fst).getD x₀

/-- Move a configuration from index set `A` to index set `B`: kept pebbles keep their value, a new
pebble at `i` gets `S` of the value at `i - 1`. -/
def trans (S : X → X) (x₀ : X) (A B : Finset ℕ) (c : List (X × ℕ)) : List (X × ℕ) :=
  (B.sort (· ≤ ·)).map (fun i => (if i ∈ A then lookup x₀ c i else S (lookup x₀ c (i - 1)), i))

/-- A vertex of the line: a step counter and a list of pebbles `(v, i)` (value, index). -/
abbrev Vtx (X : Type) := ℕ × List (X × ℕ)

/-- A vertex is valid: its step is at most `T`, its pebble indices are exactly the scheduled set
`I k` in increasing order, and the verifier accepts every pebble. -/
def Data.Valid (y : Vtx X) : Prop :=
  y.1 ≤ D.T ∧ y.2.map Prod.snd = (D.I y.1).sort (· ≤ ·) ∧ ∀ p ∈ y.2, D.V p.1 p.2 = true

/-- Successor: a valid vertex before the last step moves to the next step's index set; every other
vertex is a self-loop. -/
noncomputable def Data.succ (y : Vtx X) : Vtx X :=
  if D.Valid y ∧ y.1 < D.T then (y.1 + 1, trans D.S D.v0 (D.I y.1) (D.I (y.1 + 1)) y.2) else y

/-- Predecessor: a valid vertex after the first step moves to the previous step's index set; every
other vertex is a self-loop. -/
noncomputable def Data.pred (y : Vtx X) : Vtx X :=
  if D.Valid y ∧ 0 < y.1 then (y.1 - 1, trans D.S D.v0 (D.I y.1) (D.I (y.1 - 1)) y.2) else y

/-- Meter: `k + 1` on a valid vertex at step `k`, `0` elsewhere. -/
noncomputable def Data.meter (y : Vtx X) : ℕ := if D.Valid y then y.1 + 1 else 0

/-- The honest vertex at step `k`: the scheduled indices with the honest values `S^i(v0)`. -/
def Data.honest (k : ℕ) : Vtx X := (k, ((D.I k).sort (· ≤ ·)).map (fun i => (D.S^[i] D.v0, i)))

/-- The source of the line. -/
def Data.y0 : Vtx X := D.honest 0

/-- The EOML solution predicate of Definition 3.2 on the abstract line. -/
def Data.IsSol (y : Vtx X) : Prop :=
  (D.pred (D.succ y) ≠ y ∨ (D.succ (D.pred y) ≠ y ∧ y ≠ D.y0)) ∨
  (y ≠ D.y0 ∧ D.meter y = 1) ∨
  ((0 < D.meter y ∧ (D.meter (D.succ y) : ℤ) - D.meter y ≠ 1) ∨
   (1 < D.meter y ∧ (D.meter y : ℤ) - D.meter (D.pred y) ≠ 1))

/-- The abstract EOML line of the reduction: Bennett's schedule on `[0, L]`, plus one idle step. -/
def bennett {X : Type} (S : X → X) (V : X → ℕ → Bool) (v0 : X) (L : ℕ) : Data X :=
  ⟨S, V, v0, L, (sched 0 L).length + 1, fun k => app ((sched 0 L).take k) {0}⟩

end PPADSIS.SubexpSIS.Pebble


