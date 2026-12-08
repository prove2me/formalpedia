-- Prove2me | Definitions.hex_02.hex_05.Def_MittenQLDPC_CanonicalBasis
-- name    : MittenQLDPC_CanonicalBasis
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:41:17.972502+00:00
-- url     : https://prove2.me/theorems/020589a2-6956-554e-a696-3ace7d0fbab2
-- title:
--   Canonical logical bases (Lemma 1), square invertibility (Definition 16) and the canonical vectors $v$, $w$ of Theorem 4
-- statement:
--   `IsCanonicalLogicalBasis H_X H_Z X Z`: the families are indexed by a finite type with exactly $k=n-\operatorname{rank}H_X-\operatorname{rank}H_Z$ elements, $X_i\in\ker H_Z$, $Z_i\in\ker H_X$ and $X_i\cdot Z_j=\delta_{ij}$ (B1)-(B2). `IsSingleQubitLogicalBasis`: no $X_i$ is in $\operatorname{rowspace}H_X$, no $Z_i$ in $\operatorname{rowspace}H_Z$, and the classes of the $X_i$ (resp. $Z_i$) form a basis of $\ker H_Z/\operatorname{rowspace}H_X$ (resp. $\ker H_X/\operatorname{rowspace}H_Z$). Square invertibility (Definition 16) of $M\in\mathcal R^{r\times c}$: a choice of $r$ pivot columns (an embedding $p:\mathrm{Fin}\,r\hookrightarrow\mathrm{Fin}\,c$, any order) whose block $M_{\rm pivot}$ has $L(M_{\rm pivot})$ (`SquareInvL`) or $R(M_{\rm pivot})$ (`SquareInvR`) invertible over $\mathbb F_2$; the other $c-r$ columns are free (`FreeCol p`). `epsVec p α g` $=w^{\alpha,g}$ (free part $\epsilon^\alpha(g)$, pivot part $0$); `canonVL A p α g` $=v_A^{\alpha,g}$ (free part $\epsilon^\alpha(g)$, pivot part $y$ with $b(y)=-L(A_{\rm pivot})^{-1}L(A)b(w^{\alpha,g})$, the element of $\ker L(A)$ with that free part); `canonVR` likewise with $R$. `tensR v w` $=v\otimes_{\mathcal R}w=(v_iw_j)$; `thm4Z`, `thm4X` are the operators (B4), (B5). `qLmul g`, `qRmul g` multiply every $|G|$-block of a qubit vector by $g$ on the left, resp. right.
-- source:
--   arXiv:2607.28795v2, Lemma 1 and the definition after it, pp. 32-33; Definition 16, p. 33; (B3)-(B5), pp. 34-35

import Mathlib
import Definitions.hex_74.hex_2d.Def_ZSZLPCodes_BinaryCodes
import Definitions.hex_a4.hex_fa.Def_MittenQLDPC_LiftedProduct

set_option autoImplicit false

open Matrix

noncomputable section

/-!
# Canonical logical bases, the square invertibility condition and the canonical vectors

Bhardwaj et al., arXiv:2607.28795v2, Appendix B.1-B.2, Lemma 1 and the definition after it
(pp. 32-33), Definition 16 (p. 33), (B3) and the canonical vectors (p. 34), (B4)-(B5) (pp. 34-35).

* `IsCanonicalLogicalBasis HX HZ X Z`: the family is indexed by a type with exactly
  `k = n − rank H_X − rank H_Z` elements (the number of logical qubits), `X_i ∈ ker H_Z`,
  `Z_i ∈ ker H_X` (B1) and `X_i · Z_j = δ_{ij}` (B2) (`·` the `F₂` inner product). This is the
  paper's "most general definition of a canonical logical basis" (p. 33).
* `IsLogicalXBasis HX HZ X`: the classes `[X_i] ∈ ker H_Z / rowspace H_X` form a basis
  (independent: no nonzero combination lies in `rowspace H_X`; spanning: every `x ∈ ker H_Z` is a
  combination modulo `rowspace H_X`). `IsLogicalZBasis` likewise for `ker H_X / rowspace H_Z`.
  `IsSingleQubitLogicalBasis` is the conclusion of Lemma 1 as read here: every `X_i ∉ rowspace H_X`,
  every `Z_i ∉ rowspace H_Z`, and both families of classes are bases (dual under (B2)).
* Square invertibility (Definition 16): `M ∈ R^{r×c}` with pivot columns given by an embedding
  `p : Fin r ↪ Fin c` (the columns `p 0, …, p (r−1)`, any order: "after possibly reordering its
  columns"); `pivotBlock M p = M_pivot ∈ R^{r×r}`; `SquareInvL M p` / `SquareInvR M p` say that
  `L(M_pivot)` / `R(M_pivot)` is invertible over `F₂`. The free columns are `FreeCol p`, the columns
  outside the range of `p` (there are `c − r` of them).
* Canonical vectors (p. 34): `epsVec p α g` is the vector with `g` in free coordinate `α` and zero
  elsewhere, i.e. `w^{α,g}` (free part `ε^α(g)`, pivot part `0`). `canonVL A p α g = v_A^{α,g}` has
  free part `ε^α(g)` and pivot part `b(y) = −L(A_pivot)⁻¹ L(A) b(w^{α,g})`, so that
  `L(A) b(v_A^{α,g}) = 0` when `L(A_pivot)` is invertible; `canonVR B p β g = v_B^{β,g}` likewise with
  `R(·)`, so that `R(B) b(v_B^{β,g}) = 0`.
* `tensR v w = v ⊗_R w`, the `c₁ × c₂` matrix `(v_i w_j)` over `R`; `thm4Z` and `thm4X` are the
  operators (B4) and (B5): `Z^g_{α,β} = (b(vec(v_A^{α,g} ⊗_R w_B^{β,e})), 0)` and
  `X^g_{α,β} = (b(vec(w_A^{α,g} ⊗_R v_B^{β,e})), 0)`.
-/

namespace MittenQLDPC

open ZSZLPCodes

section Lemma1

variable {n mX mZ ι : Type*} [Fintype n] [Fintype ι] [DecidableEq ι]

/-- The hypotheses of Lemma 1 with `k` the number of logical qubits: a canonical logical basis in
the paper's sense (p. 33). -/
def IsCanonicalLogicalBasis (HX : Matrix mX n (ZMod 2)) (HZ : Matrix mZ n (ZMod 2))
    (X Z : ι → n → ZMod 2) : Prop :=
  (Fintype.card ι : ℤ) = cssDim HX HZ ∧ (∀ i, HZ *ᵥ X i = 0) ∧ (∀ i, HX *ᵥ Z i = 0) ∧
    ∀ i j, X i ⬝ᵥ Z j = if i = j then 1 else 0

/-- The classes of the `X_i` form a basis of `ker H_Z / rowspace H_X`. -/
def IsLogicalXBasis (HX : Matrix mX n (ZMod 2)) (HZ : Matrix mZ n (ZMod 2))
    (X : ι → n → ZMod 2) : Prop :=
  (∀ c : ι → ZMod 2, (∑ i, c i • X i) ∈ rowSpace HX → c = 0) ∧
    ∀ x : n → ZMod 2, HZ *ᵥ x = 0 → ∃ c : ι → ZMod 2, x - ∑ i, c i • X i ∈ rowSpace HX

/-- The classes of the `Z_i` form a basis of `ker H_X / rowspace H_Z`. -/
def IsLogicalZBasis (HX : Matrix mX n (ZMod 2)) (HZ : Matrix mZ n (ZMod 2))
    (Z : ι → n → ZMod 2) : Prop :=
  (∀ c : ι → ZMod 2, (∑ i, c i • Z i) ∈ rowSpace HZ → c = 0) ∧
    ∀ z : n → ZMod 2, HX *ᵥ z = 0 → ∃ c : ι → ZMod 2, z - ∑ i, c i • Z i ∈ rowSpace HZ

/-- Conclusion of Lemma 1: the `X_i`, `Z_i` are single-qubit logical operators of the `k` logical
qubits — none is a stabilizer, and their classes form (dual) bases of the logical spaces. -/
def IsSingleQubitLogicalBasis (HX : Matrix mX n (ZMod 2)) (HZ : Matrix mZ n (ZMod 2))
    (X Z : ι → n → ZMod 2) : Prop :=
  (∀ i, X i ∉ rowSpace HX) ∧ (∀ i, Z i ∉ rowSpace HZ) ∧ IsLogicalXBasis HX HZ X ∧
    IsLogicalZBasis HX HZ Z

end Lemma1

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

section SquareInv

variable {r c : ℕ}

/-- The pivot block `M_pivot ∈ R^{r×r}` (columns `p 0, …, p (r−1)`) (Definition 16, (B3)). -/
def pivotBlock (M : Matrix (Fin r) (Fin c) (GA G)) (p : Fin r ↪ Fin c) :
    Matrix (Fin r) (Fin r) (GA G) :=
  M.submatrix id p

/-- Square invertibility with respect to the left regular representation: `L(M_pivot)` is
invertible over `F₂` (Definition 16). -/
def SquareInvL (M : Matrix (Fin r) (Fin c) (GA G)) (p : Fin r ↪ Fin c) : Prop :=
  IsUnit (matL (pivotBlock M p))

/-- Square invertibility with respect to the right regular representation: `R(M_pivot)` is
invertible over `F₂` (Definition 16). -/
def SquareInvR (M : Matrix (Fin r) (Fin c) (GA G)) (p : Fin r ↪ Fin c) : Prop :=
  IsUnit (matR (pivotBlock M p))

/-- The free columns: those that are not pivot columns (`c − r` of them). -/
abbrev FreeCol (p : Fin r ↪ Fin c) := {j : Fin c // j ∉ Set.range p}

/-- The position of a pivot column among the pivots. -/
def pivotIdx (p : Fin r ↪ Fin c) (j : Fin c) (h : j ∈ Set.range p) : Fin r :=
  (Equiv.ofInjective p p.injective).symm ⟨j, h⟩

/-- `w^{α,g}`: free part `ε^α(g)` (the group element `g` in free coordinate `α`), pivot part `0`. -/
def epsVec (p : Fin r ↪ Fin c) (α : FreeCol p) (g : G) : Fin c → GA G :=
  fun j => if j = α.1 then gOf g else 0

/-- `v_A^{α,g} ∈ R^{c}`: free part `ε^α(g)`, pivot part `y` with
`b(y) = −L(A_pivot)⁻¹ L(A) b(w^{α,g})`, the unique element of `ker L(A)` with free part `ε^α(g)`
when `L(A_pivot)` is invertible. -/
def canonVL (A : Matrix (Fin r) (Fin c) (GA G)) (p : Fin r ↪ Fin c) (α : FreeCol p) (g : G) :
    Fin c → GA G :=
  let y : Fin r × G → ZMod 2 :=
    -((matL (pivotBlock A p))⁻¹ *ᵥ (matL A *ᵥ bvec (epsVec p α g)))
  fun j => if h : j ∈ Set.range p then ofBin (fun h' => y (pivotIdx p j h, h')) else epsVec p α g j

/-- `v_B^{β,g} ∈ R^{c}`: free part `ε^β(g)`, pivot part `y` with
`b(y) = −R(B_pivot)⁻¹ R(B) b(w^{β,g})`, the unique element of `ker R(B)` with free part `ε^β(g)`
when `R(B_pivot)` is invertible. -/
def canonVR (B : Matrix (Fin r) (Fin c) (GA G)) (p : Fin r ↪ Fin c) (β : FreeCol p) (g : G) :
    Fin c → GA G :=
  let y : Fin r × G → ZMod 2 :=
    -((matR (pivotBlock B p))⁻¹ *ᵥ (matR B *ᵥ bvec (epsVec p β g)))
  fun j => if h : j ∈ Set.range p then ofBin (fun h' => y (pivotIdx p j h, h')) else epsVec p β g j

end SquareInv

/-- `v ⊗_R w`: the `c₁ × c₂` matrix `(v_i w_j)` over `R`. -/
def tensR {c₁ c₂ : Type*} (v : c₁ → GA G) (w : c₂ → GA G) : Matrix c₁ c₂ (GA G) :=
  fun i j => v i * w j

section Thm4Ops

variable {r₁ c₁ r₂ c₂ : ℕ}

/-- `Z^g_{α,β} = (b(vec(v_A^{α,g} ⊗_R w_B^{β,e})), 0)` (B4). -/
def thm4Z (A : Matrix (Fin r₁) (Fin c₁) (GA G)) (pA : Fin r₁ ↪ Fin c₁) (pB : Fin r₂ ↪ Fin c₂)
    (α : FreeCol pA) (β : FreeCol pB) (g : G) : LPQubit (Fin r₁) (Fin c₁) (Fin r₂) (Fin c₂) G → ZMod 2 :=
  qvec (tensR (canonVL A pA α g) (epsVec pB β 1)) 0

/-- `X^g_{α,β} = (b(vec(w_A^{α,g} ⊗_R v_B^{β,e})), 0)` (B5). -/
def thm4X (B : Matrix (Fin r₂) (Fin c₂) (GA G)) (pA : Fin r₁ ↪ Fin c₁) (pB : Fin r₂ ↪ Fin c₂)
    (α : FreeCol pA) (β : FreeCol pB) (g : G) : LPQubit (Fin r₁) (Fin c₁) (Fin r₂) (Fin c₂) G → ZMod 2 :=
  qvec (tensR (epsVec pA α g) (canonVR B pB β 1)) 0

end Thm4Ops

/-- Left multiplication by `g` on every `|G|`-block of a qubit vector of `LP(A, B)`:
`b(x) ↦ b(g x)` blockwise (the action `g ·` of Theorem 1 and (B6)). -/
def qLmul {m₁ n₁ m₂ n₂ : Type*} (g : G) (x : LPQubit m₁ n₁ m₂ n₂ G → ZMod 2) :
    LPQubit m₁ n₁ m₂ n₂ G → ZMod 2
  | Sum.inl (ij, h) => x (Sum.inl (ij, g⁻¹ * h))
  | Sum.inr (ij, h) => x (Sum.inr (ij, g⁻¹ * h))

/-- Right multiplication by `g` on every `|G|`-block of a qubit vector: `b(x) ↦ b(x g)` blockwise
(the action `· g` of Theorem 1 and Remark 3). -/
def qRmul {m₁ n₁ m₂ n₂ : Type*} (g : G) (x : LPQubit m₁ n₁ m₂ n₂ G → ZMod 2) :
    LPQubit m₁ n₁ m₂ n₂ G → ZMod 2
  | Sum.inl (ij, h) => x (Sum.inl (ij, h * g⁻¹))
  | Sum.inr (ij, h) => x (Sum.inr (ij, h * g⁻¹))

end MittenQLDPC


