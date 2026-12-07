-- Prove2me | Definitions.hex_0f.hex_c8.Def_ConstTimeSurgeryHGP_BasedComplex
-- name    : ConstTimeSurgeryHGP_BasedComplex
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:09:59.905662+00:00
-- url     : https://prove2.me/theorems/0fc8de1a-fdb3-571c-ab57-cea0ecdaefe4
-- title:
--   Based chain complexes over $\mathbb F_2$, (co)homology and (co)systolic distances
-- statement:
--   A **based chain complex** $C_\bullet$ over $\mathbb F_2$ is a sequence of finite-dimensional $\mathbb F_2$-vector spaces $C_i$, $i\in\mathbb Z$, each with a fixed coordinate basis, together with boundary maps $\partial_i:C_i\to C_{i-1}$ satisfying $\partial_{i-1}\circ\partial_i=0$. Only finitely many $C_i$ are nonzero. The **coboundary** maps are the transposes $\delta^{i-1}=\partial_i^{\top}$. The homology and cohomology spaces are
--
--   $$
--   H_i(C_\bullet)=\ker\partial_i/\operatorname{im}\partial_{i+1},\qquad H^i(C_\bullet)=\ker\delta^i/\operatorname{im}\delta^{i-1}.
--   $$
--
--   For a vector $x$, $|x|$ is its Hamming weight in the fixed basis. The $i$-**systolic** and $i$-**cosystolic distances** are
--
--   $$
--   d_i(C_\bullet)=\min\{|x|:x\in\ker\partial_i\setminus\operatorname{im}\partial_{i+1}\},\qquad d^i(C_\bullet)=\min\{|x|:x\in\ker\delta^i\setminus\operatorname{im}\delta^{i-1}\},
--   $$
--
--   with values in $\mathbb N\cup\{\infty\}$; when the (co)homology space is trivial the minimum is over the empty set and the distance is $\infty$. For a CSS code $C_2\to C_1\to C_0$ ($\partial_2=H_Z^{\top}$, $\partial_1=H_X$), $d_1$ and $d^1$ are its $Z$- and $X$-distances.
--
--   The module also defines **chain maps** $f:A_\bullet\to C_\bullet$ (linear maps $f_i:A_i\to C_i$ with $\partial_C f=f\partial_A$) and **based isomorphisms** (bijections of the bases preserving degrees and all boundary-matrix entries).
--
--   These are the objects in which every statement of the mission is phrased.
--
--   **Formalization Note** A complex is stored as one finite type of basis cells, a degree function `deg : Cell → ℤ`, and one boundary matrix `bd` over `ZMod 2` whose entry `bd a b` can be nonzero only when `deg a + 1 = deg b`. A vector `x : Cell → ZMod 2` is an $i$-chain (`IsChain i x`) when it is supported on cells of degree $i$. `sysDist i` and `cosysDist i` are infima in `ℕ∞`, which equal `⊤` on the empty set, so the $\infty$ convention of the paper is built in. `HomologyVanishes i` says every $i$-cycle is a boundary, `dimAt i` is $\dim C_i$, `onesAt i` is the all-ones vector of $C_i$.
-- source:
--   Chang, He, Yoder, Zhu, Jochym-O'Connor, Constant-Time Surgery on 2D Hypergraph Product Codes with Near-Constant Space Overhead, arXiv:2603.02157v1, Section II A, eqs. (1)-(7), pp. 5-6; chain maps eq. (9), p. 6

import Mathlib

/-!
Based chain complexes over `𝔽₂` (Chang, He, Yoder, Zhu, Jochym-O'Connor,
arXiv:2603.02157v1, Section II A, eqs. (1)-(6), pp. 5-6).

A bounded based complex is stored as one finite set of basis cells, each cell carrying an
integer degree, together with the boundary matrix `∂` over `𝔽₂ = ZMod 2`; the entry
`∂ a b` can be nonzero only when `deg a + 1 = deg b`, and `∂ ∘ ∂ = 0`.  A vector
`x : Cell → 𝔽₂` "is an `i`-chain" when it is supported on cells of degree `i`; the
coboundary is the transpose `∂ᵀ`.  Hamming weights are taken in the cell basis.
-/

namespace ConstTimeSurgeryHGP

/-- A bounded based chain complex over `𝔽₂`: finitely many basis cells, an integer degree
for each cell, and a square-zero boundary matrix that lowers degrees by one
(arXiv:2603.02157v1, Section II A, eq. (1), p. 5). -/
structure BasedComplex where
  /-- The basis cells of all the spaces `C_i`, `i ∈ ℤ`. -/
  Cell : Type
  [fintype : Fintype Cell]
  [decEq : DecidableEq Cell]
  /-- The degree `i` of the space `C_i` a basis cell belongs to. -/
  deg : Cell → ℤ
  /-- The boundary matrix: column `b` is `∂ b`, row `a` its coefficient on `a`. -/
  bd : Matrix Cell Cell (ZMod 2)
  /-- `∂` maps `C_i` to `C_{i-1}`. -/
  bd_deg : ∀ a b, bd a b ≠ 0 → deg a + 1 = deg b
  /-- `∂_{i-1} ∘ ∂_i = 0`. -/
  bd_sq : bd * bd = 0

attribute [instance] BasedComplex.fintype BasedComplex.decEq

/-- Hamming weight `|x|` of a vector in the cell basis. -/
def wt {X : Type} [Fintype X] (x : X → ZMod 2) : ℕ :=
  (Finset.univ.filter fun a => x a ≠ 0).card

/-- The support `S(x)` of a vector: the set of basis indices on which it is nonzero. -/
def supp {X : Type} [Fintype X] (x : X → ZMod 2) : Finset X :=
  Finset.univ.filter fun a => x a ≠ 0

namespace BasedComplex

variable (C : BasedComplex)

/-- `x` is an `i`-chain: an element of `C_i`, i.e. supported on cells of degree `i`. -/
def IsChain (i : ℤ) (x : C.Cell → ZMod 2) : Prop :=
  ∀ a, x a ≠ 0 → C.deg a = i

/-- `x ∈ ker ∂_i`: an `i`-chain with zero boundary. -/
def IsCycle (i : ℤ) (x : C.Cell → ZMod 2) : Prop :=
  C.IsChain i x ∧ C.bd.mulVec x = 0

/-- `x ∈ im ∂_{i+1}`: the boundary of some `(i+1)`-chain. -/
def IsBoundary (i : ℤ) (x : C.Cell → ZMod 2) : Prop :=
  ∃ y, C.IsChain (i + 1) y ∧ x = C.bd.mulVec y

/-- `x ∈ ker δ^i` with `δ^i = ∂_{i+1}ᵀ`: an `i`-cochain with zero coboundary. -/
def IsCocycle (i : ℤ) (x : C.Cell → ZMod 2) : Prop :=
  C.IsChain i x ∧ C.bd.transpose.mulVec x = 0

/-- `x ∈ im δ^{i-1}` with `δ^{i-1} = ∂_iᵀ`: the coboundary of some `(i-1)`-cochain. -/
def IsCoboundary (i : ℤ) (x : C.Cell → ZMod 2) : Prop :=
  ∃ y, C.IsChain (i - 1) y ∧ x = C.bd.transpose.mulVec y

/-- The `i`-homology `H_i(C•)` vanishes: every `i`-cycle is a boundary. -/
def HomologyVanishes (i : ℤ) : Prop :=
  ∀ x, C.IsCycle i x → C.IsBoundary i x

/-- The `i`-systolic distance (5): `d_i(C•) = min {|x| : x ∈ ker ∂_i ∖ im ∂_{i+1}}`,
valued in `ℕ∞`; the minimum of the empty set is `⊤ = ∞` (trivial homology, convention of
Ref. [42], p. 6). -/
noncomputable def sysDist (i : ℤ) : ℕ∞ :=
  ⨅ (x : C.Cell → ZMod 2) (_ : C.IsCycle i x ∧ ¬ C.IsBoundary i x), (wt x : ℕ∞)

/-- The `i`-cosystolic distance (6): `d^i(C•) = min {|x| : x ∈ ker δ^i ∖ im δ^{i-1}}`,
valued in `ℕ∞`, `∞` when the cohomology is trivial. -/
noncomputable def cosysDist (i : ℤ) : ℕ∞ :=
  ⨅ (x : C.Cell → ZMod 2) (_ : C.IsCocycle i x ∧ ¬ C.IsCoboundary i x), (wt x : ℕ∞)

/-- `dim C_i`: the number of basis cells of degree `i`. -/
def dimAt (i : ℤ) : ℕ :=
  (Finset.univ.filter fun a => C.deg a = i).card

/-- The all-ones vector of `C_i`. -/
def onesAt (i : ℤ) : C.Cell → ZMod 2 :=
  fun a => if C.deg a = i then 1 else 0

/-- `C•` is concentrated in the degrees of `S` (e.g. a two-term complex `C_1 → C_0`). -/
def ConcentratedIn (S : Set ℤ) : Prop :=
  ∀ a, C.deg a ∈ S

end BasedComplex

/-- A chain map `f : A• → C•` of based complexes: a degree-preserving matrix commuting with
the boundaries, `∂_C f = f ∂_A` (Section II B, eq. (9), p. 6). -/
structure ChainMap (A C : BasedComplex) where
  /-- Column `a` is `f(a)`. -/
  mat : Matrix C.Cell A.Cell (ZMod 2)
  /-- `f_i : A_i → C_i`. -/
  mat_deg : ∀ c a, mat c a ≠ 0 → C.deg c = A.deg a
  /-- `∂_C ∘ f = f ∘ ∂_A`. -/
  comm : C.bd * mat = mat * A.bd

/-- A based isomorphism of complexes: a bijection of basis cells preserving degrees and the
boundary matrix entries. -/
structure BasedIso (C C' : BasedComplex) where
  /-- The bijection of basis cells. -/
  e : C.Cell ≃ C'.Cell
  /-- It preserves degrees. -/
  deg_eq : ∀ a, C'.deg (e a) = C.deg a
  /-- It intertwines the boundary matrices. -/
  bd_eq : ∀ a b, C'.bd (e a) (e b) = C.bd a b

end ConstTimeSurgeryHGP


