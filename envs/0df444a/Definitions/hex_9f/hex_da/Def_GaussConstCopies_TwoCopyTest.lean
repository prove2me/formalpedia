-- Prove2me | Definitions.hex_9f.hex_da.Def_GaussConstCopies_TwoCopyTest
-- name    : GaussConstCopies_TwoCopyTest
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:52:59.134534+00:00
-- url     : https://prove2.me/theorems/9fda49f9-27be-5a93-aae4-8674972ab424
-- title:
--   Abstract two-copy test: $p(\psi)$, $G$, $F_G$, $K_\psi$, $q(\psi)$, $\operatorname{grad}p$ and the three-copy operator $S$
-- statement:
--   Let $H=\ell^2(\iota)$ and let $P$ be an operator on $H\otimes H$. $P$ is a **swap-symmetric orthogonal projection** if $P^2=P=P^\dagger$ and $P$ commutes with the swap of the two copies (Section 3, p. 5).
--
--   - Acceptance probability (Eq. (3.1)): $p(\psi)=\langle\psi^{\otimes2},P\psi^{\otimes2}\rangle$.
--   - Good states and fidelity (Eq. (3.2)): $G=\{\psi:\|\psi\|=1,\ p(\psi)=1\}$ and $F_G(\psi)=\sup_{\phi\in G}|\langle\phi|\psi\rangle|$.
--   - $K_\psi=(I\otimes\langle\psi|)P(I\otimes|\psi\rangle)$ and $q(\psi)=\langle\psi|K_\psi^2|\psi\rangle$ (Eq. (3.5)).
--   - The gradient vector field (Eq. (3.4)): $\operatorname{grad}p(\psi)=4(I\otimes\langle\psi|)P|\psi\rangle^{\otimes2}-4p(\psi)|\psi\rangle$.
--   - On $H^{\otimes3}=\ell^2(\iota\times\iota\times\iota)$, $P_{ab}$ acts as $P$ on copies $a,b$ and as the identity on the third copy. A `ThreeCopyLift P` consists of three bounded operators $P_{12},P_{13},P_{23}$ with $P_{ab}(u_{ab}\otimes v_c)=(Pu)_{ab}\otimes v_c$ for all $u\in H\otimes H$ and $v\in H$. These identities determine each $P_{ab}$, and the relabelled $P\otimes I$ satisfies them, so there is exactly one such lift.
--   - The three-copy operator (Eq. (3.6)): $S=\tfrac13(P_{12}+P_{13}+P_{23})$, evaluated on $\psi^{\otimes3}$.
--
--   Pure states are represented by unit vectors; all these quantities are invariant under a global phase.
-- source:
--   Briët, Castro-Silva, Walter, Witteveen, arXiv:2610.06794v2, Section 3, Eqs. (3.1)-(3.6), pp. 5-6

import Definitions.hex_a4.hex_51.Def_GaussConstCopies_Hilbert

namespace GaussConstCopies

/-!
# Abstract two-copy tests (Section 3)

Briët, Castro-Silva, Walter, Witteveen, arXiv:2610.06794v2, Section 3, pp. 5-6,
Eqs. (3.1)-(3.6).

`H = ℓ²(ι)` for an arbitrary type `ι` (every Hilbert space), `H ⊗ H = ℓ²(ι × ι)` and
`H^{⊗3} = ℓ²(ι × ι × ι)`, the three copies being the coordinates `(i, (j, k))`.

* `IsSwapSymProj P`: `P` is an orthogonal projection on `H ⊗ H` (`P² = P = P†`) commuting with the
  swap of the two copies.
* `pAcc P ψ = ⟨ψ⊗ψ, P ψ⊗ψ⟩` (Eq. (3.1)); `goodSet P = G = {ψ unit : p(ψ) = 1}` and
  `FG P ψ = F_G(ψ) = sup_{ϕ ∈ G} |⟨ϕ|ψ⟩|` (Eq. (3.2)).
* `Kop P ψ = K_ψ = (I ⊗ ⟨ψ|) P (I ⊗ |ψ⟩)` and `qVal P ψ = q(ψ) = ⟨ψ, K_ψ² ψ⟩` (Eq. (3.5)).
* `gradField P ψ = grad p(ψ) = 4 (I ⊗ ⟨ψ|) P |ψ⟩^{⊗2} − 4 p(ψ) |ψ⟩` (Eq. (3.4)), the vector field
  of the gradient flow (3.3), taken on unit-vector representatives of pure states.
* `ThreeCopyLift P` bundles the three operators `P₁₂, P₁₃, P₂₃` on `H^{⊗3}` acting as `P` on the
  copies `a, b` and as the identity on the third: `P_{ab}(u_{ab} ⊗ v_c) = (P u)_{ab} ⊗ v_c` for all
  `u ∈ H ⊗ H`, `v ∈ H` (the embeddings `emb12`, `emb13`, `emb23` place `u` on copies `(a, b)` in
  increasing order and `v` on the remaining copy). These identities determine each `P_{ab}`
  uniquely (elementary tensors are total), and the Hilbert-space operator `P ⊗ I` composed with
  the relabelling of copies satisfies them, so the structure is inhabited by exactly one value.
* `Sop L = S = (P₁₂ + P₁₃ + P₂₃)/3` (Eq. (3.6)), and `tpow3 ψ = ψ^{⊗3}`.
-/

variable {ι : Type*}

/-- `P` is an orthogonal projection on `ℓ²(ι × ι) = H ⊗ H` that commutes with the swap. -/
def IsSwapSymProj (P : Ell2 (ι × ι) →L[ℂ] Ell2 (ι × ι)) : Prop :=
  IsStarProjection P ∧ ∀ Φ : Ell2 (ι × ι), P (swapVec Φ) = swapVec (P Φ)

/-- The acceptance probability `p(ψ) = ⟨ψ^{⊗2}, P ψ^{⊗2}⟩` (Eq. (3.1)). -/
noncomputable def pAcc (P : Ell2 (ι × ι) →L[ℂ] Ell2 (ι × ι)) (ψ : Ell2 ι) : ℝ :=
  acc P (tensorVec ψ ψ)

/-- `G = {ψ ∈ P(H) : p(ψ) = 1}`, as unit vectors (Eq. (3.2)). -/
def goodSet (P : Ell2 (ι × ι) →L[ℂ] Ell2 (ι × ι)) : Set (Ell2 ι) :=
  {ψ | ‖ψ‖ = 1 ∧ pAcc P ψ = 1}

/-- `F_G(ψ) = sup_{ϕ ∈ G} |⟨ψ|ϕ⟩|` (Eq. (3.2)). -/
noncomputable def FG (P : Ell2 (ι × ι) →L[ℂ] Ell2 (ι × ι)) (ψ : Ell2 ι) : ℝ :=
  fid (goodSet P) ψ

/-- `K_ψ = (I ⊗ ⟨ψ|) P (I ⊗ |ψ⟩)`, an operator on `H` (p. 6). -/
noncomputable def Kop (P : Ell2 (ι × ι) →L[ℂ] Ell2 (ι × ι)) (ψ : Ell2 ι) :
    Ell2 ι →L[ℂ] Ell2 ι :=
  ContinuousLinearMap.adjoint (ketRight ψ) ∘L P ∘L ketRight ψ

/-- `q(ψ) = ⟨ψ|K_ψ²|ψ⟩` (Eq. (3.5)). -/
noncomputable def qVal (P : Ell2 (ι × ι) →L[ℂ] Ell2 (ι × ι)) (ψ : Ell2 ι) : ℝ :=
  (inner ℂ ψ ((Kop P ψ ∘L Kop P ψ) ψ)).re

/-- The gradient vector field `grad p(ψ) = 4 (I ⊗ ⟨ψ|) P |ψ⟩^{⊗2} − 4 p(ψ) |ψ⟩` (Eq. (3.4)). -/
noncomputable def gradField (P : Ell2 (ι × ι) →L[ℂ] Ell2 (ι × ι)) (ψ : Ell2 ι) : Ell2 ι :=
  (4 : ℂ) • ContinuousLinearMap.adjoint (ketRight ψ) (P (tensorVec ψ ψ)) -
    ((4 * pAcc P ψ : ℝ) : ℂ) • ψ

/-- Relabelling `(i, (j, k)) ↦ ((i, k), j)`. -/
def e13 (ι : Type*) : ι × ι × ι ≃ (ι × ι) × ι where
  toFun x := ((x.1, x.2.2), x.2.1)
  invFun y := (y.1.1, (y.2, y.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- `u` on copies 1, 2 and `v` on copy 3: `(i, (j, k)) ↦ u(i, j) v(k)`. -/
noncomputable def emb12 (u : Ell2 (ι × ι)) (v : Ell2 ι) : Ell2 (ι × ι × ι) :=
  reindexVec (Equiv.prodAssoc ι ι ι).symm (tensorVec u v)

/-- `u` on copies 1, 3 and `v` on copy 2: `(i, (j, k)) ↦ u(i, k) v(j)`. -/
noncomputable def emb13 (u : Ell2 (ι × ι)) (v : Ell2 ι) : Ell2 (ι × ι × ι) :=
  reindexVec (e13 ι) (tensorVec u v)

/-- `u` on copies 2, 3 and `v` on copy 1: `(i, (j, k)) ↦ v(i) u(j, k)`. -/
noncomputable def emb23 (u : Ell2 (ι × ι)) (v : Ell2 ι) : Ell2 (ι × ι × ι) :=
  reindexVec (Equiv.prodComm ι (ι × ι)) (tensorVec u v)

/-- The three operators `P₁₂, P₁₃, P₂₃` on `H^{⊗3}`: `P_{ab}` acts as `P` on copies `a, b` and
as the identity on the remaining copy. -/
structure ThreeCopyLift (P : Ell2 (ι × ι) →L[ℂ] Ell2 (ι × ι)) where
  /-- `P₁₂ = P ⊗ I`. -/
  P12 : Ell2 (ι × ι × ι) →L[ℂ] Ell2 (ι × ι × ι)
  /-- `P₁₃`. -/
  P13 : Ell2 (ι × ι × ι) →L[ℂ] Ell2 (ι × ι × ι)
  /-- `P₂₃ = I ⊗ P`. -/
  P23 : Ell2 (ι × ι × ι) →L[ℂ] Ell2 (ι × ι × ι)
  h12 : ∀ (u : Ell2 (ι × ι)) (v : Ell2 ι), P12 (emb12 u v) = emb12 (P u) v
  h13 : ∀ (u : Ell2 (ι × ι)) (v : Ell2 ι), P13 (emb13 u v) = emb13 (P u) v
  h23 : ∀ (u : Ell2 (ι × ι)) (v : Ell2 ι), P23 (emb23 u v) = emb23 (P u) v

/-- `S = (P₁₂ + P₁₃ + P₂₃)/3` on `H^{⊗3}` (Eq. (3.6)). -/
noncomputable def Sop {P : Ell2 (ι × ι) →L[ℂ] Ell2 (ι × ι)} (L : ThreeCopyLift P) :
    Ell2 (ι × ι × ι) →L[ℂ] Ell2 (ι × ι × ι) :=
  (1 / 3 : ℂ) • (L.P12 + L.P13 + L.P23)

/-- `ψ^{⊗3} ∈ ℓ²(ι × ι × ι)`: `(i, (j, k)) ↦ ψ(i) ψ(j) ψ(k)`. -/
noncomputable def tpow3 (ψ : Ell2 ι) : Ell2 (ι × ι × ι) :=
  tensorVec ψ (tensorVec ψ ψ)

end GaussConstCopies


