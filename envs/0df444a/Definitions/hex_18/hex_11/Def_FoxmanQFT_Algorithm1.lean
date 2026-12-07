-- Prove2me | Definitions.hex_18.hex_11.Def_FoxmanQFT_Algorithm1
-- name    : FoxmanQFT_Algorithm1
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:50.199108+00:00
-- url     : https://prove2.me/theorems/181103b3-aaae-5d8d-ad1d-ffc96d2322ae
-- title:
--   Transversals of Definition 6.2, last possible factorization, the state $|\psi_2\rangle$ and Algorithm 1
-- statement:
--   This definition file models Step 5 ("Accumulate") of the separation-of-variables algorithm (Section 6, pp. 37–50).
--
--   **Transversals.** A transversal $(w_1,w_2)$ of a subalgebra $B$ in a diagram algebra $A$ is stored split as on line 2 of Algorithm 1: $w_1=\pi_1r_1$ and $w_2=r_2\pi_2$, where $\pi_1,\pi_2$ are permutation diagrams and $r_1,r_2$ are the identity, a bridge $b_{n-1}$, or a word containing a non-propagating generator $e_{n-1}$, $f_r$ or $p_n$. The flag PropZero (lines 3–7) records whether $e_{n-1}$, $f_r$ or $p_n$ occurs in $r_2$. The ordered lists $W$ of Definition 6.2 are:
--
--   1. $B_n(d)$, $n$ odd, $B=B_{n-1}(d)$: $\{((i\,n),(k\,n))\}_{i,k}$ (6.16);
--   2. $B_n(d)$, $n$ even, $B=B_{n-2}(d)$: $\{((i\,n{-}1),e_{n-1}(k\,n{-}1))\}_{i,k}$, then $\{((i\,n{-}1)(j\,n),(k\,n{-}1)(l\,n))\}$ with $i\ne j$ and $k<l$ (6.17, corrected: the paper prints $i<j$);
--   3. $B_{r,s}(d)$, $s>r$, $B=B_{r,s-1}(d)$: $\{((j\,n),(l\,n))\}$ over the right columns (6.18);
--   4. $B_{r,r}(d)$, $B=B_{r-1,r-1}(d)$: $\{((i\,r),f_r(k\,r))\}$, then $\{((i\,r)(j\,n),(k\,r)(l\,n))\}$, $i,k\le r<j,l$ (6.19);
--   5. $P_n(d)$, $B=P_{n-1}(d)$: $W_{0,4}<W_{0,3}<W_{0,2}<W_{0,1}<W_{+,3}<W_{+,2}<W_{+,1}$ as in (6.20)–(6.28).
--
--   Each half or component set is ordered lexicographically. The permutation written $(i\,a)(j\,b)$ is the permutation diagram joining $i$ with $a$ and $j$ with $b$; on the bottom side its inverse is used, joining $a$ with $k$ and $b$ with $l$.
--
--   **Last possible factorization** (Definition 6.1). For $a\in D(A)$, $a=w_1D_bw_2$ with $(w_1,w_2)$ the $j$-th element of $W$ and $D_b\in D(B)$, and no later transversal of $W$ factors $a$.
--
--   **Registers and Algorithm 1.**
--   - The $S$ register has the Fourier basis states $|\sigma,P,Q\rangle$ of $B$ together with those $|\rho,P,Q\rangle$ of $A$.
--   - The registers $L,R$ hold $|\perp\rangle|\perp\rangle$ or a transversal.
--   - For an input $|\psi_0\rangle=\sum_af(a)|a\rangle$, the state (6.30) is $|\psi_2\rangle=\sum_af(a)|w_1\rangle_L|w_2\rangle_R\widetilde{\mathrm{FT}}_B|D_b\rangle_S$.
--   - One iteration for the transversal $w'$ applies, on the $|\perp\rangle|\perp\rangle$ branch, the backward permutation gates (controlled $\rho(\pi_1^{-1})$, $\rho(\pi_2^{-1})$) and $\tilde U^\dagger$.
--   - It then exchanges $|\perp\rangle|\perp\rangle$ with $|w'\rangle$ when $S$ holds a Fourier state of $B$.
--   - Finally it applies $\tilde U$ and the forward permutation gates on the $|\perp\rangle|\perp\rangle$ branch.
--   - Algorithm 1 runs the iterations over $W$ in increasing order.
--
--   The hypotheses on an implementation of one iteration with error $\eta$ are:
--   1. $\tilde U$ and the permutation gates are unitary;
--   2. the permutation gates are within $\eta$ of the exact controlled-$\rho(\pi)$ gates, which act trivially on the Fourier states of $B$;
--   3. $\tilde U$ maps $\widetilde{\mathrm{FT}}_B|D_c\rangle$ to $\widetilde{\mathrm{FT}}_A|r_1D_cr_2\rangle$ up to $\eta$, in operator norm on the span on which Lemmas 6.5 and 6.7–6.10 control the embedding operator of Table 2;
--   4. $\tilde U^\dagger$ sends a Fourier state of $A$ that is orthogonal to the target span to a state with weight at most $\eta$ on the Fourier states of $B$.
--
--   **Formalization Note** The pair $(w_1,w_2)$ in the $L,R$ registers is stored as its index in $W$, and $|\perp\rangle|\perp\rangle$ is stored as `none`. Products of diagrams are diagram compositions, and $\widetilde{\mathrm{FT}}$ is applied to scaled basis elements.
-- source:
--   Foxman, Nehoran, Ding, Efficient Quantum Fourier Transforms For Semisimple Algebras, arXiv:2605.05337v2, Definitions 6.1–6.2 (pp. 40–41), Eq. (6.30) (p. 42), Algorithm 1 and Table 2 (pp. 48–49)

import Definitions.hex_e3.hex_6b.Def_FoxmanQFT_Section6

/-!
# Step 5 of the algorithm: transversals, last possible factorization, Algorithm 1

Foxman, Nehoran, Ding, *Efficient Quantum Fourier Transforms For Semisimple Algebras*,
arXiv:2605.05337v2, Section 6.1 (Definitions 6.1, 6.2, PDF pp. 37–42), Section 6.2 (the state
`|ψ_2⟩`, Eq. (6.30), PDF p. 42) and Section 6.5 (Algorithm 1 and Table 2, PDF pp. 47–49).

Registers. The `S` register holds a Fourier state of the subalgebra `B = A_{tB}` or of the top
algebra `A = A_m` of the chain: its basis is `(G.F tB _).Idx ⊕ G.top.Idx` (`SReg`). The two
registers `L, R` hold either the symbol `⊥` (both) or the transversal `(w_1, w_2)`; the pair is
stored as `Option (Fin W.length)`, `none` being `|⊥⟩_L ⊗ |⊥⟩_R` and `some j` the `j`-th
transversal of the ordered list `W`.

Transversals. A transversal is stored split as on line 2 of Algorithm 1:
`w_1 = π_1 r_1`, `w_2 = r_2 π_2`, with permutation diagrams `π_1, π_2`. The flag `propZero` is the
test of lines 3–7 (`e_{n-1}`, `f_r` or `p_n` occurs in `r_2`).
-/

set_option warn.classDefReducibility false

namespace FoxmanQFT

open SemisimpleQFT Matrix
open scoped BigOperators ComplexConjugate

/-! ### Permutation diagrams -/

/-- The permutation diagram of a permutation `σ` of the column numbers: the bottom vertex `c'` is
joined with the top vertex `σ(c)` (columns numbered `1, …, n`; `σ` must permute `{1, …, n}`). -/
def permDiag (n : ℕ) (σ : Equiv.Perm ℕ) : Diagram n :=
  Setoid.ker fun v : Vertex n => if v.1 then σ (col v) else col v

/-- The transposition diagram `(i j)` (PDF p. 37): the columns `i` and `j` are exchanged, every
other column is a vertical strand (`(i i)` is the identity diagram). -/
def transp (n i j : ℕ) : Diagram n := permDiag n (Equiv.swap i j)

/-- The permutation written `(i a)(j b)` in Definition 6.2 (`a ≠ b`, `i ≠ j`): it sends `a` to
`i` and `b` to `j`, i.e. in `permDiag n (pairPerm a b i j)` the bottom vertex `a'` is joined with
the top vertex `i` and `b'` with `j`. It is the product `(i a) ∘ (j' b)`, `j' = (i a)(j)`; for
`j ∉ {i, a}` this is `(i a)(j b)`. -/
def pairPerm (a b i j : ℕ) : Equiv.Perm ℕ :=
  Equiv.swap i a * Equiv.swap (Equiv.swap i a j) b

/-! ### Transversals -/

/-- A transversal `(w_1, w_2) = (π_1 r_1, r_2 π_2)` of Definitions 6.1–6.2, split into its
permutation and non-permutation parts (line 2 of Algorithm 1); `propZero` is the flag of lines
3–7. -/
structure Transversal (n : ℕ) where
  /-- The permutation part `π_1` of `w_1`. -/
  pi1 : Diagram n
  /-- The non-permutation part `r_1` of `w_1` (the identity diagram if there is none). -/
  r1 : Diagram n
  /-- The non-permutation part `r_2` of `w_2` (the identity diagram if there is none). -/
  r2 : Diagram n
  /-- The permutation part `π_2` of `w_2`. -/
  pi2 : Diagram n
  /-- `PropZero`: one of `e_{n-1}`, `f_r`, `p_n` occurs in `r_2`. -/
  propZero : Bool

namespace Transversal

variable {n : ℕ}

/-- The left transversal `w_1 = π_1 r_1`. -/
def left (w : Transversal n) : Diagram n := comp w.pi1 w.r1

/-- The right transversal `w_2 = r_2 π_2`. -/
def right (w : Transversal n) : Diagram n := comp w.r2 w.pi2

/-- The diagram `w_1 D w_2` (diagram product, Definition 4.3). -/
def apply (w : Transversal n) (D : Diagram n) : Diagram n := comp (comp w.left D) w.right

/-- The diagram `r_1 D r_2`: the product effected by the embedding operator of Table 2 (the
identity, a bridge `b_{n-1}`, or a non-propagating generator on either side). -/
def core (w : Transversal n) (D : Diagram n) : Diagram n := comp (comp w.r1 D) w.r2

/-- The diagrams `D_c ∈ D(B)` on which the paper controls the embedding operator of Table 2: all
of `D(B)` when `¬PropZero` (Lemmas 6.5, 6.10), the diagrams with `pn(r_1 D_c r_2) = 0` (i.e.
`pn(D_c) = 0` in `B`) when `PropZero` (Lemmas 6.7–6.9). -/
def Dom (w : Transversal n) (D : Diagram n) : Prop := w.propZero = false ∨ pn (w.core D) = 0

end Transversal

/-- The ordered list `[x_1, …, x_k]` of the column numbers `lo, lo + 1, …, lo + k - 1`. -/
def cols (lo k : ℕ) : List ℕ := List.range' lo k

/-- Definition 6.2, Eq. (6.16): `A = B_n(d)`, `n` odd, `B = B_{n-1}(d)`:
`W = {((i n), (k n))}_{i,k}`, ordered lexicographically. -/
def brauerOddW (n : ℕ) : List (Transversal n) :=
  (cols 1 n).flatMap fun i => (cols 1 n).map fun k =>
    { pi1 := transp n i n, r1 := one n, r2 := one n, pi2 := transp n k n, propZero := false }

/-- Definition 6.2, Eq. (6.17) (corrected): `A = B_n(d)`, `n` even, `B = B_{n-2}(d)`: first the
transversals `((i n-1), e_{n-1}(k n-1))` (Brauer, No Propagation), then the transversals
`((i n-1)(j n), (k n-1)(l n))` (Brauer 1), each half ordered lexicographically. In the second half
the top pair `(i, j)` is ordered (`i ≠ j`) and the bottom pair has `k < l`; the printed `i < j`
misses the diagrams whose two lines through the columns `n-1, n` cross (DISPROOF.md). The
permutation `(i n-1)(j n)` joins `i` with `n-1` and `j` with `n` (`pairPerm`); the bottom
permutation is its inverse `op`, joining `n-1` with `k` and `n` with `l`. -/
def brauerEvenW (n : ℕ) : List (Transversal n) :=
  ((cols 1 n).flatMap fun i => (cols 1 n).map fun k =>
    { pi1 := transp n i (n - 1), r1 := one n, r2 := contrGen n (n - 1) n,
      pi2 := transp n k (n - 1), propZero := true }) ++
  ((cols 1 n).flatMap fun i => ((cols 1 n).filter fun j => j ≠ i).flatMap fun j =>
    (cols 1 n).flatMap fun k => ((cols 1 n).filter fun l => k < l).map fun l =>
      { pi1 := permDiag n (pairPerm (n - 1) n i j), r1 := one n, r2 := one n,
        pi2 := op (permDiag n (pairPerm (n - 1) n k l)), propZero := false })

/-- Definition 6.2 for `B_n(d)`: Eq. (6.16) for `n` odd, Eq. (6.17) (corrected) for `n` even. -/
def brauerW (n : ℕ) : List (Transversal n) :=
  if n % 2 = 1 then brauerOddW n else brauerEvenW n

/-- The subalgebra of `B_n(d)` used in Step 1: `B_{n-1}(d)` for `n` odd, `B_{n-2}(d)` for `n`
even (levels of the chain `brauerLevel n`). -/
def brauerSub (n : ℕ) : ℕ := if n % 2 = 1 then n - 1 else n - 2

theorem brauerSub_le (n : ℕ) : brauerSub n ≤ n := by
  unfold brauerSub; split <;> omega

/-- Definition 6.2, Eqs. (6.18), (6.19): `A = B_{r,s}(d)` (`n = r + s` columns, wall after column
`r`, `r ≤ s`). For `s > r`, `B = B_{r,s-1}(d)` and `W = {((j n), (l n))}_{j,l}` over the right
columns `j, l ∈ {r+1, …, n}` (`π_1, π_2 ∈ S_s`, Eq. (6.4)). For `s = r`, `B = B_{r-1,r-1}(d)` and
`W` is `((i r), f_r (k r))` (Walled Brauer, No Propagation; `f_r` contracts the columns `r` and
`n = 2r`) followed by `((i r)(j n), (k r)(l n))` (Walled Brauer 2), `i, k ≤ r < j, l`, each half
ordered lexicographically. -/
def walledW (r s : ℕ) : List (Transversal (r + s)) :=
  if r < s then
    (cols (r + 1) s).flatMap fun j => (cols (r + 1) s).map fun l =>
      { pi1 := transp (r + s) j (r + s), r1 := one (r + s), r2 := one (r + s),
        pi2 := transp (r + s) l (r + s), propZero := false }
  else
    ((cols 1 r).flatMap fun i => (cols 1 r).map fun k =>
      { pi1 := transp (r + s) i r, r1 := one (r + s), r2 := contrGen (r + s) r (r + s),
        pi2 := transp (r + s) k r, propZero := true }) ++
    ((cols 1 r).flatMap fun i => (cols (r + 1) s).flatMap fun j =>
      (cols 1 r).flatMap fun k => (cols (r + 1) s).map fun l =>
        { pi1 := permDiag (r + s) (pairPerm r (r + s) i j), r1 := one (r + s), r2 := one (r + s),
          pi2 := op (permDiag (r + s) (pairPerm r (r + s) k l)), propZero := false })

/-- The subalgebra of `B_{r,s}(d)` used in Step 1: level `r + s - 1` (`B_{r,s-1}(d)`) for
`s > r`, level `r + s - 2` (`B_{r-1,r-1}(d)`) for `s = r` (chain (5.24)). -/
def walledSub (r s : ℕ) : ℕ := if r < s then r + s - 1 else r + s - 2

theorem walledSub_le (r s : ℕ) : walledSub r s ≤ r + s := by
  unfold walledSub; split <;> omega

/-- Definition 6.2, Eqs. (6.20)–(6.28): `A = P_n(d)`, `B = P_{n-1}(d)`, the seven component sets in
the order `W_{0,4} < W_{0,3} < W_{0,2} < W_{0,1} < W_{+,3} < W_{+,2} < W_{+,1}`, each ordered
lexicographically:
`W_{0,4} = {((i n-1) b_{n-1}, p_n b_{n-1} (j n-1))}`, `W_{0,3} = {((i n-1) b_{n-1}, p_n)}`,
`W_{0,2} = {(I, p_n b_{n-1} (i n-1))}`, `W_{0,1} = {(I, p_n)}`,
`W_{+,3} = {((i n), b_{n-1} (k n-1)(l n))}_{k<l}`, `W_{+,2} = {((i n-1)(j n) b_{n-1}, (k n))}_{i<j}`,
`W_{+,1} = {((i n), (k n))}`. The permutation `(i n-1)(j n)` joins `i` with `n-1` and `j` with `n`
(`pairPerm`). -/
def partitionW (n : ℕ) : List (Transversal n) :=
  ((cols 1 n).flatMap fun i => (cols 1 n).map fun j =>
    { pi1 := transp n i (n - 1), r1 := bridgeGen n (n - 1),
      r2 := comp (pointGen n n) (bridgeGen n (n - 1)), pi2 := transp n j (n - 1),
      propZero := true }) ++
  ((cols 1 n).map fun i =>
    { pi1 := transp n i (n - 1), r1 := bridgeGen n (n - 1), r2 := pointGen n n, pi2 := one n,
      propZero := true }) ++
  ((cols 1 n).map fun i =>
    { pi1 := one n, r1 := one n, r2 := comp (pointGen n n) (bridgeGen n (n - 1)),
      pi2 := transp n i (n - 1), propZero := true }) ++
  [{ pi1 := one n, r1 := one n, r2 := pointGen n n, pi2 := one n, propZero := true }] ++
  ((cols 1 n).flatMap fun i => (cols 1 n).flatMap fun k =>
    ((cols 1 n).filter fun l => k < l).map fun l =>
      { pi1 := transp n i n, r1 := one n, r2 := bridgeGen n (n - 1),
        pi2 := op (permDiag n (pairPerm (n - 1) n k l)), propZero := false }) ++
  ((cols 1 n).flatMap fun i => ((cols 1 n).filter fun j => i < j).flatMap fun j =>
    (cols 1 n).map fun k =>
      { pi1 := permDiag n (pairPerm (n - 1) n i j), r1 := bridgeGen n (n - 1), r2 := one n,
        pi2 := transp n k n, propZero := false }) ++
  ((cols 1 n).flatMap fun i => (cols 1 n).map fun k =>
    { pi1 := transp n i n, r1 := one n, r2 := one n, pi2 := transp n k n, propZero := false })

/-! ### Last possible factorization (Definition 6.1) -/

/-- Definition 6.1 (PDF p. 40, Eq. (6.15)): `a = w_1 D_b w_2` with `(w_1, w_2)` the `j`-th
transversal of `W` and `D_b ∈ D(B)` (`SB` the diagrams of `B`), and no later transversal of `W`
factors `a`. -/
def IsLastPossible {n : ℕ} (SB : Set (Diagram n)) (W : List (Transversal n)) (a : Diagram n)
    (j : Fin W.length) (Db : Diagram n) : Prop :=
  Db ∈ SB ∧ (W.get j).apply Db = a ∧
    ∀ j' : Fin W.length, j < j' → ∀ D' ∈ SB, (W.get j').apply D' ≠ a

/-! ### Registers, operators and states -/

variable {n m : ℕ} {level : ℕ → Set (Diagram n)} {d : ℕ} {V : Type} [Finite V] {B : Bratteli V}

/-- The `S` register: a Fourier state `|σ, P, Q⟩` of `B = A_{tB}` (left summand) or `|ρ, P, Q⟩` of
`A = A_m` (right summand). -/
abbrev SReg (G : ChainGT m level d B) (tB : ℕ) (htB : tB ≤ m) : Type :=
  (G.F tB htB).Idx ⊕ (G.F m le_rfl).Idx

/-- The full register `L ⊗ R ⊗ S`; `none` is `|⊥⟩_L ⊗ |⊥⟩_R`, `some j` the `j`-th transversal. -/
abbrev XReg (G : ChainGT m level d B) (tB : ℕ) (htB : tB ≤ m) (L : ℕ) : Type :=
  Option (Fin L) × SReg G tB htB

/-- `⊕_ρ ρ(π)` for a diagram `π` of the top algebra, in the adapted basis (`0` if `π ∉ A`). -/
noncomputable def rhoTop (G : ChainGT m level d B) (π : Diagram n) :
    Matrix (B.Path m) (B.Path m) ℂ := by
  classical
  exact if h : π ∈ level m then repAt G m le_rfl ⟨π, h⟩ else 0

/-- Lines 9 and 17 (exact gates): a controlled-`ρ(π_1)` gate on the row register and a
controlled-`ρ(π_2)` gate on the column register, acting on the Fourier states of `A`; the
Fourier states of `B` are left unchanged (Fig. 11 caption, PDF p. 48). -/
noncomputable def permOp (G : ChainGT m level d B) (tB : ℕ) (htB : tB ≤ m) (π₁ π₂ : Diagram n) :
    Matrix (SReg G tB htB) (SReg G tB htB) ℂ :=
  Matrix.fromBlocks 1 0 0
    (ctrlRow (G.F m le_rfl) (rhoTop G π₁) * ctrlCol (G.F m le_rfl) (rhoTop G π₂))

/-- `F̃T_B |b⟩` for the scaled basis element `b` of the diagram `D` of `B = A_{tB}` (`0` if `D` is
not a diagram of `B`). -/
noncomputable def ftAt (G : ChainGT m level d B) (t : ℕ) (ht : t ≤ m) (D : Diagram n) :
    (G.F t ht).Idx → ℂ := by
  classical
  exact fun p => ∑ c : level t,
    if c.1 = D then (G.F t ht).FTtilde (diagBasis (level t) d) p c else 0

/-- Lines 10–16: the hypotheses on an implementation of one iteration for the transversal `w`,
with error `η`:
1. the implemented embedding operator `Ũ` (Table 2), the backward permutation gates `P̃_b` (line 9)
   and the forward permutation gates `P̃_f` (line 17) are unitaries on the `S` register;
2. `P̃_f` is within `η` of the exact controlled `ρ(π_1)`, `ρ(π_2)` gates, `P̃_b` of the exact
   controlled `ρ(π_1^{-1})`, `ρ(π_2^{-1})` gates (`π^{-1} = π^{op}` for a permutation diagram);
3. on the controlled span (the domain of Lemmas 6.5, 6.7–6.10), `Ũ` maps `F̃T_B|D_c⟩` to
   `F̃T_A|r_1 D_c r_2⟩` (scaled basis elements) up to `η`, in operator norm on that span;
4. (correction, see `lemma_6_11`) the adjoint `Ũ†` maps every Fourier state of `A` orthogonal to
   `span{F̃T_A|r_1 D_c r_2⟩ : D_c in the controlled span}` to a state with at most `η` weight on
   the Fourier states of `B`. -/
def IsIterImpl (G : ChainGT m level d B) (tB : ℕ) (htB : tB ≤ m) (w : Transversal n)
    (U Pf Pb : Matrix (SReg G tB htB) (SReg G tB htB) ℂ) (η : ℝ) : Prop :=
  U ∈ Matrix.unitaryGroup (SReg G tB htB) ℂ ∧
  Pf ∈ Matrix.unitaryGroup (SReg G tB htB) ℂ ∧
  Pb ∈ Matrix.unitaryGroup (SReg G tB htB) ℂ ∧
  (∀ v : SReg G tB htB → ℂ,
    vnorm (Pf *ᵥ v - permOp G tB htB w.pi1 w.pi2 *ᵥ v) ≤ η * vnorm v) ∧
  (∀ v : SReg G tB htB → ℂ,
    vnorm (Pb *ᵥ v - permOp G tB htB (op w.pi1) (op w.pi2) *ᵥ v) ≤ η * vnorm v) ∧
  (∀ c : level tB → ℂ, (∀ D : level tB, ¬ w.Dom D.1 → c D = 0) →
    vnorm (U *ᵥ Sum.elim (∑ D : level tB, c D • ftAt G tB htB D.1) (fun _ => 0) -
        Sum.elim (fun _ => 0) (∑ D : level tB, c D • ftAt G m le_rfl (w.core D.1))) ≤
      η * vnorm (∑ D : level tB, c D • ftAt G tB htB D.1)) ∧
  (∀ z : (G.F m le_rfl).Idx → ℂ,
    (∀ D : level tB, w.Dom D.1 → ∑ p, conj (ftAt G m le_rfl (w.core D.1) p) * z p = 0) →
    vnorm (fun p : (G.F tB htB).Idx => (Uᴴ *ᵥ Sum.elim (fun _ => 0) z) (Sum.inl p)) ≤ η * vnorm z)

/-- Apply `M` to the `S` register on the branch `|⊥⟩_L ⊗ |⊥⟩_R` (lines 8–11 and 15–18). -/
noncomputable def onBot {G : ChainGT m level d B} {tB : ℕ} {htB : tB ≤ m} (L : ℕ)
    (M : Matrix (SReg G tB htB) (SReg G tB htB) ℂ) :
    Matrix (XReg G tB htB L) (XReg G tB htB L) ℂ :=
  Matrix.of fun x y =>
    if x.1 = y.1 then (if y.1 = none then M x.2 y.2 else if x.2 = y.2 then 1 else 0) else 0

/-- Exchange `none` (`|⊥⟩|⊥⟩`) with `some j` (`|w'_1⟩|w'_2⟩`), fixing every other value. -/
def swapBot {L : ℕ} (j : Fin L) (o : Option (Fin L)) : Option (Fin L) :=
  if o = none then some j else if o = some j then none else o

/-- Lines 12–14: if `S` contains a Fourier state of `B`, exchange `|⊥⟩_L ⊗ |⊥⟩_R` with
`|w'_1⟩_L ⊗ |w'_2⟩_R`, fixing all other basis vectors. -/
noncomputable def swapCtrl {G : ChainGT m level d B} {tB : ℕ} {htB : tB ≤ m} {L : ℕ} (j : Fin L) :
    Matrix (XReg G tB htB L) (XReg G tB htB L) ℂ :=
  Matrix.of fun x y =>
    if x.2 = y.2 then
      (if y.2.isLeft then (if x.1 = swapBot j y.1 then 1 else 0) else if x.1 = y.1 then 1 else 0)
    else 0

/-- One iteration of the loop of Algorithm 1 for the `j`-th transversal: lines 8–11
(`P̃_b` then `Ũ†` on the `⊥` branch), lines 12–14 (`swapCtrl`), lines 15–18 (`Ũ` then `P̃_f` on the
`⊥` branch). -/
noncomputable def iterOp {G : ChainGT m level d B} {tB : ℕ} {htB : tB ≤ m} {L : ℕ} (j : Fin L)
    (U Pf Pb : Matrix (SReg G tB htB) (SReg G tB htB) ℂ) :
    Matrix (XReg G tB htB L) (XReg G tB htB L) ℂ :=
  onBot L (Pf * U) * swapCtrl j * onBot L (Uᴴ * Pb)

/-- Algorithm 1 (PDF p. 48): the iterations for the transversals `0, 1, …, L-1` of the ordered
list `W` (ascending order, as in the proof on PDF pp. 49–50), with the implementations `U j`,
`Pf j`, `Pb j` of iteration `j`. -/
noncomputable def algorithmOne {G : ChainGT m level d B} {tB : ℕ} {htB : tB ≤ m} (L : ℕ)
    (U Pf Pb : Fin L → Matrix (SReg G tB htB) (SReg G tB htB) ℂ) :
    Matrix (XReg G tB htB L) (XReg G tB htB L) ℂ :=
  (List.finRange L).foldl (fun M j => iterOp j (U j) (Pf j) (Pb j) * M) 1

/-- Eq. (6.30) / (6.66) (PDF pp. 42, 47): the state
`|ψ_2⟩ = Σ_a f(a) |w_1⟩_L ⊗ |w_2⟩_R ⊗ F̃T_B|D_b⟩_S` for the input `|ψ_0⟩ = Σ_a f(a)|a⟩`, where
`a = w_1 D_b w_2` is the last possible factorization: `widx a` is the index of `(w_1, w_2)` in `W`
and `fb a` is `D_b`. -/
noncomputable def psiTwo (G : ChainGT m level d B) (tB : ℕ) (htB : tB ≤ m) (L : ℕ)
    (f : level m → ℂ) (widx : level m → Fin L) (fb : level m → level tB) :
    XReg G tB htB L → ℂ := by
  classical
  exact fun x => ∑ a : level m, f a *
    (if x.1 = some (widx a) then
      Sum.elim (fun p => (G.F tB htB).FTtilde (diagBasis (level tB) d) p (fb a)) (fun _ => 0) x.2
    else 0)

/-- Eq. (6.67) (PDF p. 49): `Σ_a f(a) |⊥⟩_L ⊗ |⊥⟩_R ⊗ F̃T_A|D_a⟩_S`. -/
noncomputable def psiTarget (G : ChainGT m level d B) (tB : ℕ) (htB : tB ≤ m) (L : ℕ)
    (f : level m → ℂ) : XReg G tB htB L → ℂ := by
  classical
  exact fun x => if x.1 = none then
      Sum.elim (fun _ => 0) ((G.F m le_rfl).FTtilde (diagBasis (level m) d) *ᵥ f) x.2
    else 0

end FoxmanQFT


