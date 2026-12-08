-- Prove2me | Definitions.hex_2e.hex_9b.Def_ChainMapHierarchy_ChainMapComplex
-- name    : ChainMapHierarchy_ChainMapComplex
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:25:35.864592+00:00
-- url     : https://prove2.me/theorems/2e9ba191-24e7-50d7-917e-0857e68ac976
-- title:
--   Dual, shift, tensor product, the chain map complex $[C^\bullet,D_\bullet]$, the iterated complexes $[C[\ell]]$ and the sparsity degree
-- statement:
--   Over $\mathbb F_2$, with the conventions of Section III:
--   * the **dual** $C^\bullet$ organized as a chain complex: dual basis, $C^j$ in chain degree $-j$, boundary $d=\partial^{\mathsf T}$ (p. 20, Eq. (56)); the **shift** $C[j]_k=C_{k-j}$ (Definition III.7);
--   * the **tensor product** $(X\otimes Y)_j=\bigoplus_iX_{-i}\otimes Y_{i+j}$ with $\partial(x\otimes y)=\partial x\otimes y+x\otimes\partial y$ (Definition III.17);
--   * the **internal hom** $[X,Y]$: degree-$j$ chains are collections of maps $X_k\to Y_{k+j}$ ($\oplus$ over $k$) in the elementary-map basis $E_{(x,y)}:x\mapsto y$, with $\partial f=\partial_Y f+f\partial_X$; the **chain map complex** of Definition III.14 is $[C^\bullet,D_\bullet]=[C^\vee,D]$: chains $f_{j,i}:C^i\to D_{j-i}$ and $(\partial f)_i=\partial f_{j,i}+f_{j,i+1}d$ (Eqs. (47)-(48)); its $0$-cycles are the chain maps $C^\bullet\to D_\bullet$ (Definition III.4) and its $0$-boundaries the null homotopies $\partial Q+Qd$ (Definition III.10);
--   * the **chain map hierarchy** (Definition III.19): for a tuple $(C_{(i_1)},\dots,C_{(i_\ell)})$, $[C[1]]=C_{(i_1)}$ and $[C[\ell]]=[C_{(i_\ell)}^\bullet,[C[\ell-1]]_\bullet]$ ($C^{\ell-1}Z$-type orientation, p. 23), with its product basis read as $\ell$-tuples $(x_1,\dots,x_\ell)$; the repeated tensor product $C_{(i_1)}\otimes\cdots\otimes C_{(i_\ell)}$;
--   * the **all-degree-zero tensor** $f^{e_1\cdots e_\ell}_{0\cdots0}$ of a chain $f$ and its **sparsity degree** $\Delta(f)=\max_j\max_{e_j}|f(e_j)|$ (Eqs. (72)-(73)); a matrix is sparse with bound $w$ if every row and column has at most $w$ nonzero entries.
-- source:
--   Sahay, Long, Khemani, Computing with qLDPC Codes by Climbing the Chain Map Hierarchy, arXiv:2609.02999v1, Definitions III.7, III.14, III.17, III.19, III.21, pp. 14-24

import Mathlib
import Definitions.hex_f1.hex_22.Def_ChainMapHierarchy_BasedComplex

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

namespace ChainMapHierarchy

/-!
# Dual, shift, tensor product, chain map complex and the chain map hierarchy over `𝔽₂`

arXiv:2609.02999v1, Definitions III.7 (p. 14), III.14 (pp. 17-18), III.17 (p. 20), III.19
(p. 22), III.21 (p. 24), Eqs. (54)-(56), (64)-(66), (71)-(73).

Conventions (fixed once, as the paper does):
* `C.dual` is the cochain complex `C^•` organized as a chain complex (p. 20, below Eq. (55)):
  the basis is the dual basis, `C^j` sits in chain degree `-j`, and the boundary is the
  coboundary `d = ∂ᵀ`.
* `C.shift j` is `C[j]_•` with `C[j]_k = C_{k-j}` (Definition III.7, chain version).
* `tensor X Y` is `X_• ⊗ Y_•` with `(X ⊗ Y)_j = ⊕_i X_{-i} ⊗ Y_{i+j}` and
  `∂(x ⊗ y) = ∂x ⊗ y + x ⊗ ∂y` (Definition III.17; no signs over `𝔽₂`).
* `ihom X Y` is the internal hom of chain complexes over `𝔽₂`: degree-`j` chains are collections
  of maps `X_k → Y_{k+j}`, with boundary `∂f = ∂_Y ∘ f + f ∘ ∂_X`. The chain map complex of
  Definition III.14 is `[C^•, D_•] = ihom C.dual D`: its degree-`j` chains are collections of
  maps `f_{j,i} : C^i → D_{j-i}`, and `∂f = ∂f + f d` (Eq. (48)).
* Its privileged basis is the elementary-map basis (below Lemma III.12, p. 16): the basis element
  `(x, y)` is the map sending the basis element `x` to `y` and every other basis element to `0`.
-/

namespace BasedComplex

variable {R : Type} [CommRing R]

/-- The cochain complex `C^•` organized as a chain complex (p. 20): dual basis, `C^j` in chain
degree `-j`, boundary `d = ∂ᵀ`. -/
def dual (C : BasedComplex R) : BasedComplex R where
  ι := C.ι
  deg := fun x => -C.deg x
  bd := C.bdᵀ

/-- The shifted complex `C[j]_•`, `C[j]_k = C_{k-j}` (Definition III.7). -/
def shift (C : BasedComplex R) (j : ℤ) : BasedComplex R where
  ι := C.ι
  deg := fun x => C.deg x + j
  bd := C.bd

/-- The weight bound "every row and every column of the matrix `M` has at most `w` nonzero
entries" (sparse matrices, Definitions III.1 and III.4). -/
def MatSparse {α β : Type} [Fintype α] [Fintype β] (M : Matrix α β R) (w : ℕ) : Prop :=
  (∀ a, (Finset.univ.filter fun b => M a b ≠ 0).card ≤ w) ∧
    (∀ b, (Finset.univ.filter fun a => M a b ≠ 0).card ≤ w)

end BasedComplex

open BasedComplex

/-- The tensor product `X_• ⊗ Y_•` over `𝔽₂` (Definition III.17, Eqs. (54)-(55)): product basis,
degree `deg x + deg y`, and `∂(x ⊗ y) = (∂x) ⊗ y + x ⊗ (∂y)`. -/
def tensor (X Y : F2Complex) : F2Complex where
  ι := X.ι × Y.ι
  deg := fun p => X.deg p.1 + Y.deg p.2
  bd := fun q p => (if q.2 = p.2 then X.bd q.1 p.1 else 0) + (if q.1 = p.1 then Y.bd q.2 p.2 else 0)

/-- The elementary map `E_{(x,y)} : x ↦ y` (zero on the other basis elements), as a matrix
from `X`-coordinates to `Y`-coordinates. -/
def elemMap {R : Type} [CommRing R] (X Y : BasedComplex R) (p : X.ι × Y.ι) : Matrix Y.ι X.ι R :=
  fun y x => if x = p.1 ∧ y = p.2 then 1 else 0

/-- The boundary of the internal hom over `𝔽₂` on maps: `∂f = ∂_Y ∘ f + f ∘ ∂_X`
(Eq. (48) with `X = C^•`, where `∂_X = d`). -/
def homBd (X Y : F2Complex) (f : Matrix Y.ι X.ι (ZMod 2)) : Matrix Y.ι X.ι (ZMod 2) :=
  Y.bd * f + f * X.bd

/-- The internal hom `[X, Y]` of chain complexes over `𝔽₂`, in the elementary-map basis: the
basis element `(x, y)` is `E_{(x,y)} : x ↦ y`, of degree `deg y - deg x`, and the boundary matrix
is the matrix of `f ↦ ∂_Y ∘ f + f ∘ ∂_X` in this basis. -/
def ihom (X Y : F2Complex) : F2Complex where
  ι := X.ι × Y.ι
  deg := fun p => Y.deg p.2 - X.deg p.1
  bd := fun q p => homBd X Y (elemMap X Y p) q.2 q.1

/-- The chain map complex `[C^•, D_•]` of Definition III.14: degree-`j` chains are collections of
maps `f_{j,i} : C^i → D_{j-i}` (`⊕` over `i`, Eq. (47)), with `(∂f)_i = ∂ f_{j,i} + f_{j,i+1} d`
(Eq. (48)). -/
abbrev chainMapComplex (C D : F2Complex) : F2Complex := ihom C.dual D

/-- A chain `f` of `[X, Y]`, read as the map it denotes: `toMap f y x` is the coefficient of `y` in
`f(x)`. -/
def toMap {X Y : F2Complex} (f : (ihom X Y).ι → ZMod 2) : Matrix Y.ι X.ι (ZMod 2) :=
  fun y x => f (x, y)

/-- Apply a chain `f` of `[X, Y]`, read as a map, to a chain `v` of `X` (e.g. a chain map of
`[C^•, D_•]` applied to a cochain of `C`, Eq. (21)). -/
def applyMap {X Y : F2Complex} (f : (ihom X Y).ι → ZMod 2) (v : X.ι → ZMod 2) : Y.ι → ZMod 2 :=
  toMap f *ᵥ v

/-- The iterated chain map complex of the chain map hierarchy with `C^{ℓ-1}Z`-type orientation
(Definition III.19 and p. 23), for a tuple `C = (C_(i1), …, C_(iℓ))` of length `ℓ = n + 1`:
`[C[1]] = C_(i1)` and `[C[ℓ]] = [C_(iℓ)^•, [C[ℓ-1]]_•]`, nested to the right, opposite to the tuple
order. -/
def iterHom : (n : ℕ) → (Fin (n + 1) → F2Complex) → F2Complex
  | 0, C => C 0
  | n + 1, C => ihom (C (Fin.last (n + 1))).dual (iterHom n fun j => C j.castSucc)

/-- The product basis of `[C[ℓ]]` (p. 23: "their tensor product carries the corresponding product
basis"): the basis element of the iterated chain map complex as an `ℓ`-tuple `(x_1, …, x_ℓ)` with
`x_j ∈ B(C_(ij))` (its `ℓ` tensor legs, Eq. (68)). -/
def tupleOf : (n : ℕ) → (C : Fin (n + 1) → F2Complex) → (iterHom n C).ι → ∀ j, (C j).ι
  | 0, C, x => fun j => Fin.cases (motive := fun j => (C j).ι) x (fun i => i.elim0) j
  | n + 1, C, x => fun j =>
      Fin.lastCases (motive := fun j => (C j).ι) x.1
        (fun i => tupleOf n (fun j => C j.castSucc) x.2 i) j

/-- The repeated tensor product `C_(i1) ⊗ C_(i2) ⊗ ⋯ ⊗ C_(iℓ)` of Eq. (67), nested to the left
(p. 23: `[C_(i3)^•, [C_(i2)^•, C_(i1)•]] ≃ C_(i1)• ⊗ C_(i2)• ⊗ C_(i3)•`). -/
def iterTensor : (n : ℕ) → (Fin (n + 1) → F2Complex) → F2Complex
  | 0, C => C 0
  | n + 1, C => tensor (iterTensor n fun j => C j.castSucc) (C (Fin.last (n + 1)))

/-- The product basis of the repeated tensor product, as `ℓ`-tuples. -/
def tensorTupleOf : (n : ℕ) → (C : Fin (n + 1) → F2Complex) → (iterTensor n C).ι → ∀ j, (C j).ι
  | 0, C, x => fun j => Fin.cases (motive := fun j => (C j).ι) x (fun i => i.elim0) j
  | n + 1, C, x => fun j =>
      Fin.lastCases (motive := fun j => (C j).ι) x.2
        (fun i => tensorTupleOf n (fun j => C j.castSucc) x.1 i) j

/-- The `ℓ`-fold tensor power `C^{⊗ℓ}`, `ℓ = n + 1`. -/
abbrev tensorPow (C : F2Complex) (n : ℕ) : F2Complex := iterTensor n fun _ => C

/-- The all-degree-zero component of a chain `f` of `[C[ℓ]]` as an `ℓ`-leg tensor
(p. 24): `f^{e_1 ⋯ e_ℓ}_{0⋯0} = f(x)` for the basis element `x` whose legs are the qubits
`e_j ∈ B((C_(ij))_0)`, and `0` on basis elements with a leg of nonzero degree. -/
def physTensor (n : ℕ) (C : Fin (n + 1) → F2Complex) (f : (iterHom n C).ι → ZMod 2)
    (x : (iterHom n C).ι) : ZMod 2 :=
  if ∀ j, (C j).deg (tupleOf n C x j) = 0 then f x else 0

/-- The sparsity degree of a chain `f` of `[C[ℓ]]` (Eq. (73)):
`Δ(f) = max_j max_{e_j ∈ B((C_(ij))_0)} |f(e_j)|`, where `|f(e_j)|` is the number of nonzero
entries of the all-degree-zero tensor with its `j`-th leg fixed to `e_j` (Eq. (72)). -/
def sparsityDegree (n : ℕ) (C : Fin (n + 1) → F2Complex) (f : (iterHom n C).ι → ZMod 2) : ℕ :=
  Finset.univ.sup fun (p : Σ j : Fin (n + 1), (C j).ι) =>
    (Finset.univ.filter fun x : (iterHom n C).ι =>
      tupleOf n C x p.1 = p.2 ∧ physTensor n C f x ≠ 0).card

end ChainMapHierarchy


