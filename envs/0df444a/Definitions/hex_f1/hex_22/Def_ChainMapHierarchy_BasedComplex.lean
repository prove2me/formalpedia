-- Prove2me | Definitions.hex_f1.hex_22.Def_ChainMapHierarchy_BasedComplex
-- name    : ChainMapHierarchy_BasedComplex
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:21:43.699636+00:00
-- url     : https://prove2.me/theorems/f122cea9-0ea7-5b14-be71-c3c73ad40c73
-- title:
--   Based chain complexes over a commutative ring, (co)cycles, (co)boundaries, (co)homology, sparsity, chain isomorphisms and (co)homology bases
-- statement:
--   A **based chain complex** over a commutative ring $R$ (Definitions III.1 and B.1) is encoded by one finite set $\iota$ of basis elements graded by $\deg:\iota\to\mathbb Z$ ($B(C_j)=\{x:\deg x=j\}$) and the matrix $\partial$ of all boundary maps in these bases ($\partial_{xy}$ is the coefficient of $x$ in $\partial y$). It is a chain complex (`IsChainComplex`) when $\partial_{xy}\neq0\Rightarrow\deg x+1=\deg y$ and $\partial\partial=0$.
--
--   Chains and, through the dual basis ($b(b')=\delta_{bb'}$), cochains are vectors $\iota\to R$; the coboundary is $d=\partial^{\mathsf T}$ (p. 10). For each degree $j$: the $j$-cycles $\ker\partial_j$, $j$-boundaries $\operatorname{im}\partial_{j+1}$, $j$-cocycles $\ker d_{j+1}$, $j$-coboundaries $\operatorname{im}d_j$, homology $H_j$ and cohomology $H^j$ (Eq. (17)), and the pairing $a(b)=\sum_x a_xb_x$. The complex is **sparse with bound $w$** if every row and column of $\partial$ has at most $w$ nonzero entries. The qubits are $B(C_0)$.
--
--   A **chain isomorphism** is a linear equivalence of chain modules preserving every degree and commuting with $\partial$. A basis of $H_j$ (resp. $H^j$) is given by (co)cycle representatives that together with the (co)boundaries span the (co)cycles and are independent modulo (co)boundaries.
--
--   **Formalization Note.** The finite total basis makes every complex bounded, as in Definition B.1; Definition III.1 only asks for a finite basis in each degree.
-- source:
--   Sahay, Long, Khemani, Computing with qLDPC Codes by Climbing the Chain Map Hierarchy, arXiv:2609.02999v1, Definition III.1, p. 10; Definition B.1, p. 61

import Mathlib

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

namespace ChainMapHierarchy

/-!
# Based chain complexes (Definitions III.1 and B.1)

Sahay, Long, Khemani, *Computing with qLDPC Codes by Climbing the Chain Map Hierarchy*,
arXiv:2609.02999v1, Definition III.1 (p. 10) and Definition B.1 (p. 61).

A based chain complex over a commutative ring `R` is encoded by one finite type `ι` of basis
elements (the disjoint union of the privileged bases `B(C_j)`), a degree function
`deg : ι → ℤ` (`x ∈ B(C_j)` iff `deg x = j`) and the matrix `bd` of all boundary maps in these
bases: `bd x y` is the coefficient of the basis element `x` in `∂ y`. A chain is a vector
`ι → R`; a `j`-chain is one supported on degree `j`. The dual basis identifies cochains with
vectors `ι → R` as well (`b(b') = δ_{b,b'}`), and the coboundary is the transpose `d = ∂ᵀ`
(p. 10: "In this basis, we have `d_j = ∂_jᵀ` as matrices").

The finite total basis makes every complex bounded (finitely many nonzero `C_j`), as in
Definition B.1; Definition III.1 asks only for a finite basis in each degree.
-/

/-- The data of a based chain complex over `R` (Definitions III.1 and B.1): a finite basis `ι`
graded by `deg`, and a boundary matrix `bd` (`bd x y` = coefficient of `x` in `∂ y`). The chain
complex axioms (`∂` lowers the degree by one, `∂ ∘ ∂ = 0`) are the separate predicate
`BasedComplex.IsChainComplex`, so that constructions (tensor products, internal homs) are plain
data and the statements that they are complexes are theorems. -/
structure BasedComplex (R : Type) [CommRing R] where
  /-- the disjoint union of the privileged bases `B(C_j)` -/
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  /-- the degree of a basis element -/
  deg : ι → ℤ
  /-- the boundary maps as one matrix: `bd x y` is the coefficient of `x` in `∂ y` -/
  bd : Matrix ι ι R

attribute [instance] BasedComplex.fin BasedComplex.dec

/-- Based chain complexes over the binary field `𝔽₂ = ZMod 2` (Definition III.1). -/
abbrev F2Complex := BasedComplex (ZMod 2)

namespace BasedComplex

variable {R : Type} [CommRing R] (C : BasedComplex R)

/-- The chain complex axioms of Definition III.1 / B.1: `∂_j` maps `C_j` to `C_{j-1}` (the matrix
entry `bd x y` vanishes unless `deg x + 1 = deg y`) and `∂_j ∘ ∂_{j+1} = 0`. -/
def IsChainComplex : Prop :=
  (∀ x y, C.bd x y ≠ 0 → C.deg x + 1 = C.deg y) ∧ C.bd * C.bd = 0

/-- The vectors supported on basis elements of degree `j`: the `j`-chains `C_j` (and, through the
dual basis, the `j`-cochains `C^j`). -/
def degSubmodule (j : ℤ) : Submodule R (C.ι → R) where
  carrier := {v | ∀ x, C.deg x ≠ j → v x = 0}
  add_mem' := by
    intro a b ha hb x hx
    simp [ha x hx, hb x hx]
  zero_mem' := by
    intro x _
    rfl
  smul_mem' := by
    intro c a ha x hx
    simp [ha x hx]

/-- The boundary map `∂` on chains. -/
def bdMap : (C.ι → R) →ₗ[R] (C.ι → R) := Matrix.mulVecLin C.bd

/-- The coboundary map `d = ∂ᵀ` on cochains (`d_{j+1} x = x ∘ ∂_{j+1}`). -/
def cobdMap : (C.ι → R) →ₗ[R] (C.ι → R) := Matrix.mulVecLin C.bdᵀ

/-- The `j`-cycles `ker ∂_j ⊆ C_j`. -/
def cycles (j : ℤ) : Submodule R (C.ι → R) := C.degSubmodule j ⊓ LinearMap.ker C.bdMap

/-- The `j`-boundaries `im ∂_{j+1} ⊆ C_j`. -/
def boundaries (j : ℤ) : Submodule R (C.ι → R) := C.degSubmodule j ⊓ LinearMap.range C.bdMap

/-- The `j`-cocycles `ker d_{j+1} ⊆ C^j`. -/
def cocycles (j : ℤ) : Submodule R (C.ι → R) := C.degSubmodule j ⊓ LinearMap.ker C.cobdMap

/-- The `j`-coboundaries `im d_j ⊆ C^j`. -/
def coboundaries (j : ℤ) : Submodule R (C.ι → R) :=
  C.degSubmodule j ⊓ LinearMap.range C.cobdMap

/-- Homology `H_j = ker ∂_j / im ∂_{j+1}` (Eq. (17)). -/
abbrev homology (j : ℤ) : Type :=
  C.cycles j ⧸ (C.boundaries j).comap (C.cycles j).subtype

/-- Cohomology `H^j = ker d_{j+1} / im d_j` (Eq. (17)). -/
abbrev cohomology (j : ℤ) : Type :=
  C.cocycles j ⧸ (C.coboundaries j).comap (C.cocycles j).subtype

/-- The pairing of a cochain `a` with a chain `b`: `a(b) = Σ_x a_x b_x`. -/
def pair (a b : C.ι → R) : R := ∑ x, a x * b x

/-- The weight bound "every row and every column of `∂` has at most `w` nonzero entries": the
quantitative form of *sparse* in Definition III.1 (O(1) entries per row and column). -/
def IsSparse (w : ℕ) : Prop :=
  (∀ x, (Finset.univ.filter fun y => C.bd x y ≠ 0).card ≤ w) ∧
    (∀ y, (Finset.univ.filter fun x => C.bd x y ≠ 0).card ≤ w)

/-- The physical qubits `B(C_0)` (p. 10: "each qubit indexed by a basis element `e ∈ B(C_0)`"). -/
abbrev Qubit : Type := {x : C.ι // C.deg x = 0}

/-- The basis elements of degree `k`, `B(C_k)` (used for the ancilla qubits `B(C_{-1})` of the
hypergraph cluster state, Definition III.6). -/
abbrev BasisAt (k : ℤ) : Type := {x : C.ι // C.deg x = k}

end BasedComplex

/-- A chain isomorphism between based complexes over `R`: an `R`-linear equivalence of the chain
modules that maps `j`-chains onto `j`-chains for every `j` and commutes with the boundary maps. -/
structure ChainIso {R : Type} [CommRing R] (X Y : BasedComplex R) where
  /-- the componentwise isomorphism -/
  toEquiv : (X.ι → R) ≃ₗ[R] (Y.ι → R)
  /-- it preserves degrees -/
  map_deg : ∀ (j : ℤ) (v : X.ι → R), v ∈ X.degSubmodule j ↔ toEquiv v ∈ Y.degSubmodule j
  /-- it is a chain map -/
  comm_bd : ∀ v, toEquiv (X.bdMap v) = Y.bdMap (toEquiv v)

/-- A basis of the homology `H_j(C)` given by cycle representatives: every `zrep α` is a
`j`-cycle, the representatives together with the boundaries span the `j`-cycles, and no
nontrivial combination of them is a boundary. -/
structure HomBasis {R : Type} [CommRing R] (C : BasedComplex R) (j : ℤ) where
  /-- the number of classes, `dim H_j` -/
  k : ℕ
  /-- cycle representatives of the basis classes -/
  zrep : Fin k → C.ι → R
  rep_mem : ∀ α, zrep α ∈ C.cycles j
  span_eq : C.boundaries j ⊔ Submodule.span R (Set.range zrep) = C.cycles j
  indep : ∀ c : Fin k → R, (∑ α, c α • zrep α) ∈ C.boundaries j → c = 0

/-- A basis of the cohomology `H^j(C)` given by cocycle representatives (as `HomBasis`). -/
structure CohomBasis {R : Type} [CommRing R] (C : BasedComplex R) (j : ℤ) where
  /-- the number of classes, `dim H^j` -/
  k : ℕ
  /-- cocycle representatives of the basis classes -/
  xrep : Fin k → C.ι → R
  rep_mem : ∀ α, xrep α ∈ C.cocycles j
  span_eq : C.coboundaries j ⊔ Submodule.span R (Set.range xrep) = C.cocycles j
  indep : ∀ c : Fin k → R, (∑ α, c α • xrep α) ∈ C.coboundaries j → c = 0

end ChainMapHierarchy


