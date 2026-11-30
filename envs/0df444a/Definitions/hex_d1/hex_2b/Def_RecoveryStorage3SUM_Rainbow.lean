-- Prove2me | Definitions.hex_d1.hex_2b.Def_RecoveryStorage3SUM_Rainbow
-- name    : RecoveryStorage3SUM_Rainbow
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T04:15:58.418554+00:00
-- url     : https://prove2.me/theorems/d12b7294-2a05-4139-b974-48badf6bee24
-- title:
--   Rainbow tables with column-wise affine hashing
-- statement:
--   Rainbow tables for inverting a map $g$ on $[P]=\{0,\dots,P-1\}$, $P$ prime, with column-wise affine hashing.
--
--   A **table** consists of $m$ start points $s_1,\dots,s_m\in[P]$ and $t$ column hashes $(a_j,b_j)\in[P]^2$. Chain $i$ is defined by
--
--   $$x_{i,0}=s_i,\qquad x_{i,j+1}=\bigl(a_j\,g(x_{i,j})+b_j\bigr)\bmod P\quad(j<t),$$
--
--   and its **end** is $x_{i,t}$. The table **finds** a value $y$ at column $j$ if some chain has $g(x_{i,j})=y$ and every chain with the same end as chain $i$ also satisfies $g(x_{i',j})=y$. In that case, looking up the end reached from $(a_jy+b_j)\bmod P$ returns a chain whose column-$j$ point is a preimage of $y$, whichever chain with that end is stored.
--
--   The file also defines:
--
--   - the uniform law `tableSpace` of a table;
--   - the collision count $|\{(u,v)\in[P]^2:g(u)=g(v)\}|$;
--   - the uniform probability `uprob`.
--
--   These are the objects of a rigorous Hellman/Fiat–Naor-type inverter with $S^2T=\widetilde O(N^3q(f))$, which serves Lemma 2.3 of the source (Fiat–Naor, p.6). The rainbow organisation, in which each column has its own pairwise-independent hash, makes chains in different columns exactly independent.
--
--   **Formalization Note.** Columns beyond $t$ repeat the end; `Found` quantifies over columns $j<t$.
-- source:
--   Carmel, Kosoburd, Krauthgamer, STOC 2027 submission #561, Lemma 2.3 (Fiat–Naor), p.6, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf ; Fiat–Naor, SIAM J. Comput. 29(3) 1999, https://doi.org/10.1137/S0097539795280512 (time/space tradeoff T S^2 = N^3 q(f))

import Mathlib

set_option autoImplicit false

namespace RecoveryStorage3SUM.Rainbow

/-!
# Rainbow tables with column-wise affine hashing

A table for a map `g` on `[P]` (`P` prime) consists of `m` start points `s i ∈ [P]` and `t` column
hashes `(a_j, b_j) ∈ [P]²`. Chain `i` is `x_{i,0} = s i`, `x_{i,j+1} = (a_j · g(x_{i,j}) + b_j) mod P`
for `j < t`; its end is `x_{i,t}`. A value `y` is *found* by the table at column `j` if some chain has
its column-`j` point in `g⁻¹(y)` and every chain with the same end also has its column-`j` point in
`g⁻¹(y)`; then a lookup of the end reached from `(a_j y + b_j) mod P` returns a chain whose column-`j`
point is a preimage of `y`.
-/

/-- One hashing step with parameters `ab = (a, b)`: `x ↦ (a · g(x) + b) mod P`. -/
def hstep (P : ℕ) (g : ℕ → ℕ) (ab : ℕ × ℕ) (x : ℕ) : ℕ := (ab.1 * g x + ab.2) % P

/-- The column-`j` point of the chain started at `s`; columns beyond `t` repeat the end. -/
def chainPt (P : ℕ) (g : ℕ → ℕ) {t : ℕ} (hs : Fin t → ℕ × ℕ) (s : ℕ) : ℕ → ℕ
  | 0 => s
  | j + 1 => if h : j < t then hstep P g (hs ⟨j, h⟩) (chainPt P g hs s j) else chainPt P g hs s j

/-- The end `x_{·,t}` of the chain started at `s`. -/
def chainEnd (P : ℕ) (g : ℕ → ℕ) {t : ℕ} (hs : Fin t → ℕ × ℕ) (s : ℕ) : ℕ := chainPt P g hs s t

/-- The table `(s, hs)` finds `y` at column `j`. -/
def FoundAt (P : ℕ) (g : ℕ → ℕ) {m t : ℕ} (s : Fin m → ℕ) (hs : Fin t → ℕ × ℕ) (y : ℕ) (j : Fin t) :
    Prop :=
  ∃ i : Fin m, g (chainPt P g hs (s i) j) = y ∧
    ∀ i' : Fin m, chainEnd P g hs (s i') = chainEnd P g hs (s i) → g (chainPt P g hs (s i') j) = y

/-- The table finds `y` at some column. -/
def Found (P : ℕ) (g : ℕ → ℕ) {m t : ℕ} (s : Fin m → ℕ) (hs : Fin t → ℕ × ℕ) (y : ℕ) : Prop :=
  ∃ j : Fin t, FoundAt P g s hs y j

/-- The uniform law of one table: `m` start points in `[P]` and `t` hash pairs in `[P]²`. -/
def tableSpace (P m t : ℕ) : Finset ((Fin m → ℕ) × (Fin t → ℕ × ℕ)) :=
  Fintype.piFinset (fun _ : Fin m => Finset.range P) ×ˢ
    Fintype.piFinset (fun _ : Fin t => Finset.range P ×ˢ Finset.range P)

/-- The collision count `|{(u, v) ∈ [P]² : g u = g v}|`. -/
def collCount (P : ℕ) (g : ℕ → ℕ) : ℕ :=
  ((Finset.range P ×ˢ Finset.range P).filter fun uv => g uv.1 = g uv.2).card

open Classical in
/-- The probability of `E` under the uniform law on `S` (`0` for empty `S`). -/
noncomputable def uprob {α : Type*} (S : Finset α) (E : α → Prop) : ℝ :=
  ((S.filter E).card : ℝ) / (S.card : ℝ)

end RecoveryStorage3SUM.Rainbow


