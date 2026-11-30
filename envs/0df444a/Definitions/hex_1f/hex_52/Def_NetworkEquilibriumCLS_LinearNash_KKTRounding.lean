-- Prove2me | Definitions.hex_1f.hex_52.Def_NetworkEquilibriumCLS_LinearNash_KKTRounding
-- name    : NetworkEquilibriumCLS_LinearNash_KKTRounding
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T01:38:03.779523+00:00
-- url     : https://prove2.me/theorems/1f52c91f-2e1f-4fb9-a748-6c1ebb88b409
-- title:
--   Exact KKT rounding by level selection and Gauss–Jordan elimination
-- statement:
--   The explicit rounding procedure used to turn an approximate KKT point of a box-constrained quadratic into an exact one (Lemma 2.2, after Fearnley–Goldberg–Hollender–Savani, Lemma A.1). It works with exact rational arithmetic only; no linear program is solved.
--
--   Let $p(z)=\tfrac12 z^\top Qz+c^\top z$ on $[0,1]^m$ be a rational quadratic. Write $N$ for the bit length of its input encoding, $F(z)=Qz+c$, and $D_0$ for the product of the denominators of all entries of $Q$ and $c$. Set
--   $$a=8(N+1)^2+1,\qquad \tau_j=2^{a j-a-3Na}\ (0\le j\le 3N),\qquad \varepsilon(N)=2^{-(a+3Na+1)}.$$
--
--   Given a rational point $z$, the decoder proceeds in four steps.
--
--   1. **Level selection.** It forms the $3m$ numbers $z_i$, $1-z_i$ and $|F_i(z)|$. It picks the least level $j\le 3N$ such that none of them lies in $[\tau_j,\tau_{j+1})$, and sets $\tau=\tau_j$.
--   2. **Linear system.** For every $i$ it adds a row:
--      - $x_i=0$ if $z_i<\tau$;
--      - $x_i=1$ if $1-z_i<\tau$;
--      - $D_0F_i(x)=0$ if $|F_i(z)|<\tau$.
--
--      All rows have integer coefficients.
--   3. **Elimination.** It runs Gauss–Jordan elimination column by column on the augmented matrix, recording pivot rows and pivot columns.
--   4. **Output.** Every non-pivot coordinate keeps its value $z_c$. Every pivot coordinate is solved from its reduced row.
--
--   The definition also provides:
--   - `roundEps x` $=\varepsilon(|x|)$, the tolerance computed from the input string $x$;
--   - `roundDecode p zs`, the decoder applied to the quadratic $p$ and the rational list `zs`, with $N=|\mathrm{enc}(p)|$.
--
--   **Formalization Note** Matrices are lists of rational rows (`Mat`), and the elimination state records the matrix together with the pivot rows and pivot columns (`St`). `ent R i c` reads an entry with default $0$.
-- source:
--   Anagnostides, Panageas and Yan, STOC 2027 submission #653, Lemma 2.2 (p.6); Fearnley, Goldberg, Hollender and Savani, The Complexity of Computing KKT Solutions of Quadratic Programs, arXiv:2311.13738v2, Appendix A, Lemma A.1 (p.45) — explicit rational implementation of the rounding step

import Mathlib
import Definitions.hex_37.hex_c6.Def_NetworkEquilibriumCLS_LinearNash_Encoding

set_option autoImplicit false

namespace NetworkEquilibriumCLS.LinearNash.KKTRound

open Finset

abbrev Mat := List (List ℚ)
abbrev St := Mat × List ℕ × List ℕ

def ent (R : Mat) (i c : ℕ) : ℚ := (R.getD i []).getD c 0

def findP (R : Mat) (pv : List ℕ) (k j : ℕ) : ℕ :=
  (List.range k).findIdx (fun i => decide (i ∉ pv ∧ ent R i j ≠ 0))

def elim (R : Mat) (k W ip j : ℕ) : Mat :=
  (List.range k).map (fun t => (List.range W).map (fun c =>
    if t = ip then ent R ip c / ent R ip j else ent R t c - ent R t j * (ent R ip c / ent R ip j)))

def gstep (k W : ℕ) (s : St) (j : ℕ) : St :=
  if findP s.1 s.2.1 k j < k then
    (elim s.1 k W (findP s.1 s.2.1 k j) j, s.2.1 ++ [findP s.1 s.2.1 k j], s.2.2 ++ [j])
  else s

def gaussN (k W : ℕ) (R0 : Mat) (n : ℕ) : St := (List.range n).foldl (gstep k W) (R0, [], [])

def yOut (s : St) (m : ℕ) (z : ℕ → ℚ) (c : ℕ) : ℚ :=
  if c ∈ s.2.2 then
    ent s.1 (s.2.1.getD (s.2.2.idxOf c) 0) m -
      ∑ c' ∈ range m, (if c' ∈ s.2.2 then 0 else ent s.1 (s.2.1.getD (s.2.2.idxOf c) 0) c' * z c')
  else z c

def aE (N : ℕ) : ℕ := 8 * (N + 1) ^ 2 + 1
def tau (N j : ℕ) : ℚ := 2 ^ (aE N * j) / 2 ^ (aE N + 3 * N * aE N)
def epsN (N : ℕ) : ℚ := 1 / 2 ^ (aE N + 3 * N * aE N + 1)

def fv (m : ℕ) (QL : List (List ℚ)) (cL : List ℚ) (z : ℕ → ℚ) (i : ℕ) : ℚ :=
  ∑ j ∈ range m, ent QL i j * z j + cL.getD i 0

def valsL (m : ℕ) (QL : List (List ℚ)) (cL zL : List ℚ) : List ℚ :=
  (List.range m).flatMap (fun i => [zL.getD i 0, 1 - zL.getD i 0, |fv m QL cL (fun j => zL.getD j 0) i|])

def goodB (N : ℕ) (vs : List ℚ) (j : ℕ) : Bool :=
  vs.all (fun v => !(decide (tau N j ≤ v) && decide (v < tau N (j + 1))))

def lev (N : ℕ) (vs : List ℚ) : ℕ := (List.range (3 * N + 1)).findIdx (goodB N vs)

def D0f (QL : List (List ℚ)) (cL : List ℚ) : ℕ := ((QL.flatten ++ cL).map Rat.den).prod

def eRow (m i : ℕ) (r : ℚ) : List ℚ :=
  (List.range (m + 1)).map (fun c => if c = m then r else if c = i then 1 else 0)

def mRow (m : ℕ) (D : ℚ) (QL : List (List ℚ)) (cL : List ℚ) (i : ℕ) : List ℚ :=
  (List.range (m + 1)).map (fun c => if c = m then -(D * cL.getD i 0) else D * ent QL i c)

def rowsFor (m : ℕ) (τ D : ℚ) (QL : List (List ℚ)) (cL zL : List ℚ) (i : ℕ) : List (List ℚ) :=
  (if zL.getD i 0 < τ then [eRow m i 0] else []) ++ (if 1 - zL.getD i 0 < τ then [eRow m i 1] else []) ++
    (if |fv m QL cL (fun j => zL.getD j 0) i| < τ then [mRow m D QL cL i] else [])

def sysR (m : ℕ) (τ D : ℚ) (QL : List (List ℚ)) (cL zL : List ℚ) : List (List ℚ) :=
  (List.range m).flatMap (rowsFor m τ D QL cL zL)

def decodeL (N m : ℕ) (QL : List (List ℚ)) (cL zL : List ℚ) : List ℚ :=
  let R0 := sysR m (tau N (lev N (valsL m QL cL zL))) (D0f QL cL) QL cL zL
  (List.range m).map (yOut (gaussN R0.length (m + 1) R0 m) m (fun j => zL.getD j 0))

def qRows {m : ℕ} (p : Quadratic m) : List (List ℚ) := List.ofFn (fun i => List.ofFn (p.Q i))

def qLin {m : ℕ} (p : Quadratic m) : List ℚ := List.ofFn p.c

def roundEps (x : List Bool) : ℚ := epsN x.length

def roundDecode {m : ℕ} (p : Quadratic m) (zs : List ℚ) : List ℚ :=
  decodeL (encQuadratic p).length m (qRows p) (qLin p) zs

end NetworkEquilibriumCLS.LinearNash.KKTRound


