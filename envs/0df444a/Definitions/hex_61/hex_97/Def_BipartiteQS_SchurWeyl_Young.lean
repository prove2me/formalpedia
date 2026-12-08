-- Prove2me | Definitions.hex_61.hex_97.Def_BipartiteQS_SchurWeyl_Young
-- name    : BipartiteQS_SchurWeyl_Young
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:02:05.26864+00:00
-- url     : https://prove2.me/theorems/6197c66f-df0f-565e-9acb-ce6512fe98cc
-- title:
--   Young frames $\lambda\vdash(k,d)$, standard and semistandard Young tableaux, row and column groups $R(T)$, $C(T)$, the Young symmetriser $e_T=r_Tc_T$, frequency vectors, majorisation and $|v_T\rangle$
-- statement:
--   - **Young frames** (p. 10). A frame is a nonincreasing tuple $\lambda=(\lambda_1,\dots,\lambda_r)$ of nonnegative integers with $\sum_i\lambda_i=k$. With $r=d$ these are the frames $\lambda\vdash(k,d)$ (at most $d$ rows). With $r=k$ they are all frames $\lambda\vdash k$, since a partition of $k$ has at most $k$ nonzero rows. Zero rows are padding. The boxes are the pairs $(i,j)$ with $j<\lambda_i$.
--   - **Young tableaux** (p. 11). A tableau with the numbers $1,\dots,k$, each in one box, is a bijection from the boxes to $\{1,\dots,k\}$. It is *standard* if the numbers increase to the right and downwards. A *semistandard* tableau with numbers $\{1,\dots,d\}$ weakly increases to the right and strictly increases downwards. For $g\in S_k$, $gT$ replaces every number $j$ by $g(j)$.
--   - **Row and column groups** (p. 11). $R(T)$ ($C(T)$) is the set of permutations that map every number to a number in the same row (column) of $T$. In $\mathcal A(S_k)$: $r_T=\sum_{\pi\in R(T)}\pi$, $c_T=\sum_{\pi\in C(T)}\operatorname{sgn}(\pi)\pi$ and the **Young symmetriser** $e_T=r_Tc_T$ (1.10).
--   - **Frequency and majorisation** (p. 24). The frequency vector $f$ of a word counts the positions carrying each letter. $f\prec\lambda$ means that for every $l$ the sum of the $l$ largest $f_j$ is at most $\lambda_1+\cdots+\lambda_l$, with equal totals.
--   - **$|v_T\rangle$** (p. 24) is the basis word with the letter $i$ at the positions in row $i$ of $T$. $\lambda$ has at most $d$ rows if $\lambda_i=0$ for $i>d$.
--
--   **Formalization Note** Numbers, rows, columns and letters are $0$-based.
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, §1.2.1, pp. 10–12, (1.10); §1.4.1, p. 24

import Mathlib
import Definitions.hex_5c.hex_b4.Def_BipartiteQS_SchurWeyl_GroupAlgebra
import Definitions.hex_63.hex_78.Def_BipartiteQS_SchurWeyl_TensorActions

set_option autoImplicit false

/-!
# Young frames, Young tableaux, the Young symmetriser and majorisation

Christandl, *The Structure of Bipartite Quantum States* (PhD thesis, 2006),
arXiv:quant-ph/0604183v1, §1.2.1 (pp. 10–12), §1.2.2 (p. 14) and §1.4.1 (p. 24).

Conventions.
* A **Young frame** `λ = (λ₁, …, λ_r)` is a nonincreasing tuple of nonnegative integers (p. 10);
  `Frame k r` collects those with `∑ λ_i = k`. So `Frame k d` is the set of frames
  `λ ⊢ (k, d)` (at most `d` rows, `k` boxes), and `Frame k k` is the set of all frames `λ ⊢ k`
  (a partition of `k` has at most `k` nonzero rows); rows of length `0` are padding.
* The boxes of `λ` are the pairs `(i, j)` (row `i`, column `j`, both `0`-based) with `j < λ_i`.
* A Young tableau with the numbers `1, …, k` each in one box is a bijection `T : boxes ≃ Fin k`
  (numbers `0`-based); it is **standard** when the numbers increase to the right and downwards
  (p. 11). `g T` (for `g ∈ S_k`) is the tableau obtained by replacing every number `j` by
  `g(j)`, i.e. `T.trans g`.
* A **semistandard** tableau with numbers `{1, …, d}` (here `Fin d`) weakly increases to the right
  and strictly increases downwards (p. 11).
* `R(T)` (`C(T)`) is the set of permutations of `{1, …, k}` that map every number to a number in
  the same row (column) of `T`; `r_T = ∑_{π ∈ R(T)} π`, `c_T = ∑_{π ∈ C(T)} sgn(π) π` and the
  **Young symmetriser** `e_T = r_T c_T` (1.10), elements of `A(S_k)` (p. 11).
-/

namespace BipartiteQS.SchurWeyl

open Matrix
open scoped Kronecker

/-- **Young frames** `λ ⊢ (k, r)` (p. 10): nonincreasing `λ : Fin r → ℕ` with `∑_i λ_i = k`. -/
abbrev Frame (k r : ℕ) := {fr : Fin r → ℕ // Antitone fr ∧ ∑ i, fr i = k}

instance (k r : ℕ) : Finite (Frame k r) := by
  refine Finite.of_injective
    (fun fr : Frame k r => fun i => (⟨fr.1 i, Nat.lt_succ_of_le ?_⟩ : Fin (k + 1))) ?_
  · calc fr.1 i ≤ ∑ j, fr.1 j :=
          Finset.single_le_sum (fun j _ => Nat.zero_le (fr.1 j)) (Finset.mem_univ i)
      _ = k := fr.2.2
  · intro a b h
    apply Subtype.ext
    funext i
    have := congrFun h i
    simpa using congrArg Fin.val this

noncomputable instance (k r : ℕ) : Fintype (Frame k r) := Fintype.ofFinite _

/-- The boxes of the frame `λ`: pairs `(i, j)` (row `i`, column `j`) with `j < λ_i`. -/
abbrev Box {k r : ℕ} (fr : Frame k r) := {c : Fin r × Fin k // c.2.val < fr.1 c.1}

/-- A **standard Young tableau** (p. 11): the numbers increase to the right along each row and
downwards along each column. -/
def IsStandard {k r : ℕ} {fr : Frame k r} (T : Box fr ≃ Fin k) : Prop :=
  (∀ a b : Box fr, a.1.1 = b.1.1 → a.1.2 < b.1.2 → T a < T b) ∧
    (∀ a b : Box fr, a.1.2 = b.1.2 → a.1.1 < b.1.1 → T a < T b)

/-- The standard Young tableaux of frame `λ`. -/
abbrev StdTableau {k r : ℕ} (fr : Frame k r) := {T : Box fr ≃ Fin k // IsStandard T}

noncomputable instance {k r : ℕ} (fr : Frame k r) : Fintype (StdTableau fr) := Fintype.ofFinite _

/-- **Semistandard Young tableaux** of frame `λ` with numbers in `{1, …, d}` (p. 11): weakly
increasing to the right, strictly increasing downwards. -/
abbrev SSYT {k r : ℕ} (fr : Frame k r) (d : ℕ) :=
  {T : Box fr → Fin d //
    (∀ a b : Box fr, a.1.1 = b.1.1 → a.1.2 ≤ b.1.2 → T a ≤ T b) ∧
      (∀ a b : Box fr, a.1.2 = b.1.2 → a.1.1 < b.1.1 → T a < T b)}

noncomputable instance {k r : ℕ} (fr : Frame k r) (d : ℕ) : Fintype (SSYT fr d) :=
  Fintype.ofFinite _

/-- The row of `T` containing the number `j`. -/
def rowOf {k r : ℕ} {fr : Frame k r} (T : Box fr ≃ Fin k) (j : Fin k) : Fin r := (T.symm j).1.1

/-- The column of `T` containing the number `j`. -/
def colOf {k r : ℕ} {fr : Frame k r} (T : Box fr ≃ Fin k) (j : Fin k) : Fin k := (T.symm j).1.2

/-- `R(T)` (p. 11): permutations obtained by permuting the numbers within each row of `T`. -/
def rowGroup {k r : ℕ} {fr : Frame k r} (T : Box fr ≃ Fin k) : Finset (Equiv.Perm (Fin k)) :=
  Finset.univ.filter fun π => ∀ j, rowOf T (π j) = rowOf T j

/-- `C(T)` (p. 11): permutations obtained by permuting the numbers within each column of `T`. -/
def colGroup {k r : ℕ} {fr : Frame k r} (T : Box fr ≃ Fin k) : Finset (Equiv.Perm (Fin k)) :=
  Finset.univ.filter fun π => ∀ j, colOf T (π j) = colOf T j

/-- `r_T = ∑_{π ∈ R(T)} π ∈ A(S_k)` (p. 11). -/
noncomputable def rowSym {k r : ℕ} {fr : Frame k r} (T : Box fr ≃ Fin k) :
    MonoidAlgebra ℂ (Equiv.Perm (Fin k)) :=
  ∑ π ∈ rowGroup T, MonoidAlgebra.single π 1

/-- `c_T = ∑_{π ∈ C(T)} sgn(π) π ∈ A(S_k)` (p. 11). -/
noncomputable def colSym {k r : ℕ} {fr : Frame k r} (T : Box fr ≃ Fin k) :
    MonoidAlgebra ℂ (Equiv.Perm (Fin k)) :=
  ∑ π ∈ colGroup T, MonoidAlgebra.single π ((Equiv.Perm.sign π : ℤ) : ℂ)

/-- The **Young symmetriser** `e_T = r_T c_T` (1.10), p. 11. -/
noncomputable def youngSym {k r : ℕ} {fr : Frame k r} (T : Box fr ≃ Fin k) :
    MonoidAlgebra ℂ (Equiv.Perm (Fin k)) :=
  rowSym T * colSym T

/-- The frame `λ` as an integer vector (for the lexicographic order). -/
def Frame.toInt {k r : ℕ} (fr : Frame k r) : Fin r → ℤ := fun i => (fr.1 i : ℤ)

/-- `λ` has at most `d` nonzero rows. -/
def AtMostRows {k r : ℕ} (fr : Frame k r) (d : ℕ) : Prop := ∀ i : Fin r, d ≤ i.val → fr.1 i = 0

/-- The frequency distribution `f` of a basis vector (p. 24): `f_j` is the number of positions
of the word `w` carrying the letter `j`. -/
def freq {d k : ℕ} (w : Word d k) (j : Fin d) : ℕ :=
  (Finset.univ.filter fun m : Fin k => w m = j).card

/-- The sum of the `l` largest entries of `f`. -/
def topSum {d : ℕ} (f : Fin d → ℕ) (l : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin d)).powerset.filter fun S => S.card ≤ l).sup fun S => ∑ j ∈ S, f j

/-- **Majorisation** `f ≺ λ` of a vector `f ∈ ℕ^d` by a frame `λ ∈ ℕ^r` (nonincreasing), both
padded with zeros: for every `l`, the sum of the `l` largest entries of `f` is at most
`λ₁ + ⋯ + λ_l`, and the totals agree. The frequency vector is compared after sorting (p. 24). -/
def Majorized {d r : ℕ} (f : Fin d → ℕ) (fr : Fin r → ℕ) : Prop :=
  (∀ l : ℕ, topSum f l ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < l), fr i) ∧
    ∑ j, f j = ∑ i, fr i

/-- `|v_T⟩` (p. 24): the basis word with the letter `i` at the positions in row `i` of `T`. -/
def vT {k r : ℕ} {fr : Frame k r} (T : Box fr ≃ Fin k) : Word r k := fun m => rowOf T m

end BipartiteQS.SchurWeyl


