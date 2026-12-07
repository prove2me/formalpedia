-- Prove2me | Definitions.hex_3e.hex_07.Def_HaagDuality2D_TensorNetwork
-- name    : HaagDuality2D_TensorNetwork
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:03.933781+00:00
-- url     : https://prove2.me/theorems/3e070101-add7-5bce-93fb-e240da0761dd
-- title:
--   The 2D C*-weak Hopf tensor network: $\Phi_{\partial x}$, $\kappa_{\partial x}$, $\Gamma_\Lambda$, $\rho_{\partial\Lambda}$, $\Phi_{\partial\Lambda}$, $Q_\Lambda$, $\Theta$
-- statement:
--   Fix a C\*-weak Hopf algebra $A$ and a faithful $*$-representation $\Phi:A\to\operatorname{End}H$, $H=\mathbb C^n$. The dual representation on $H^*$ is $\bar\Phi(x)=(\Phi\circ J(x))^t$ (Eq. (47)). For $f\in A^*$, $b(f)$ is the element of $\operatorname{Im}\Phi$ with $\operatorname{Tr}(b(f)\Phi(x))=\langle f,x\rangle$ (the analogue of Eq. (51)).
--
--   Every edge carries the bond space $H$. A site $x$ carries the physical space $H_x=H^*_{\text{left}}\otimes H^*_{\text{bottom}}\otimes H_{\text{right}}\otimes H_{\text{top}}$ (Eq. (69)), so the site algebra is $M_{n^4}$. The single-site maps are (Eqs. (71)–(73))
--   $$\Phi_{\partial x}=(\bar\Phi\otimes\bar\Phi\otimes\Phi\otimes\Phi)\circ\Delta^{(3)},\qquad \Gamma_x=\Phi_{\partial x}(\Omega)\circ\kappa_{\partial x},$$
--   $$\kappa_{\partial x}=(b(\omega)^{1/4}\Phi(\xi)^{1/4})^t\otimes(b(\omega)^{1/4}\Phi(g)^{-1/4})^t\otimes b(\omega)^{1/4}\Phi(g)^{-1/4}\otimes b(\omega)^{1/4}\Phi(\xi)^{1/4},\quad g=\xi_L\xi_R^{-1}.$$
--   For finite $\Lambda$, $\Gamma_\Lambda=\bigotimes_{x\in\Lambda}\Gamma_x\circ(\mathrm{Id}_{\partial\Lambda}\otimes\bigotimes_{e\in\Lambda^\circ}|\mathrm{Id}_e\rangle):H_{\partial\Lambda}\to H_\Lambda$ (Eq. (74)), $\rho_{\partial\Lambda}=\Gamma_\Lambda^\dagger\Gamma_\Lambda$ (Definition 3.5.1), and $\Phi_{\partial\Lambda}=(\bigotimes_{\partial^\leftarrow\Lambda}\bar\Phi\otimes\bigotimes_{\partial^\to\Lambda}\Phi)\circ\Delta^{(|\partial\Lambda|-1)}$ with coproduct factors in anticlockwise order along $\partial\Lambda$ (Eq. (80)).
--
--   More generally, a network on $\Lambda$ of site tensors with an operator $w_e$ on every edge contracts, on an interior edge, the leg at the head with the leg at the tail through $w_e$ (for $w_e=1$ this is $|\mathrm{Id}_e\rangle$), and applies $w_e$ (on $\partial^\to\Lambda$) or $w_e^t$ (on $\partial^\leftarrow\Lambda$) to the boundary input. A boundary weight $\tilde\kappa_{\partial\Lambda}=\bigotimes_{e\in\partial\Lambda}\tilde\kappa_e$ is **valid** (Remark 3.4.7) if every $\tilde\kappa_e$ is positive definite and the network of the $\Phi_{\partial x}(\Omega)$ with $\tilde\kappa_e$ on $\partial\Lambda$ and the interior weights (77) — $b(\omega)^{1/2}\Phi(g)^{1/2}$ on the right-most edge of each plaquette inside $\Lambda$, $b(\omega)^{1/2}\Phi(\xi)^{1/2}$ on every other interior edge — equals $\Gamma_\Lambda$. With a valid choice, $Q_\Lambda=\Gamma_\Lambda\tilde\kappa_{\partial\Lambda}^{-2}\Gamma_\Lambda^\dagger$ (Eq. (86)); the interaction of Theorem 3.6.1 is $\Theta(\Sigma)=\mathrm{Id}-Q_\Sigma$ on plaquettes and $0$ otherwise; and $\omega_{\Lambda,X}(O)=\langle\Gamma_\Lambda(X),O\,\Gamma_\Lambda(X)\rangle$ (Corollary 3.7.3). Single-plaquette networks with an operator on an inner edge or with $\Psi(\phi)$ inserted into the virtual ring of one site serve to state Lemma 3.4.6.
--
--   These objects define the topologically ordered tensor network states whose Haag duality is the goal of the mission.
--
--   **Formalization Note** Operators are matrices indexed by basis labels of the tensor factors ($H^*$ with the dual basis, in which transposes are transposed matrices). An iterated coproduct paired with matrix-entry functionals is an iterated convolution product $(f_1\star\cdots\star f_m)(x)=\langle f_1\otimes\cdots\otimes f_m,\Delta^{(m-1)}x\rangle$; inserting $\Psi(\phi)$ into the virtual ring between two legs inserts $\phi$ at that place of the product, by Eqs. (50)–(51). $\Phi$ is a unital $*$-homomorphism into $M_n(\mathbb C)$. $b(f)$, the boundary enumeration and the valid boundary weight in $Q_\Lambda$ are chosen with `Classical.epsilon`; their existence is the faithfulness of $\Phi$, Remark 3.4.5 and Remark 3.4.7. Real powers of matrices are the continuous functional calculus.
-- source:
--   Y. Ogata, D. Pérez-García, A. Ruiz-de-Alarcón, Haag Duality for 2D Quantum Spin Systems, arXiv:2509.23734v2, p. 13-15, 19-28, 38, Eqs. (47)-(51), (69)-(77), (80), (86), Remark 3.4.7, Definition 3.5.1, Theorem 3.6.1 (Θ), Corollary 3.7.3 (ω_{Λ,X})

import Mathlib
import Definitions.hex_e6.hex_e8.Def_HaagDuality2D_WeakHopf
import Definitions.hex_f8.hex_dd.Def_HaagDuality2D_Lattice
import Definitions.hex_f2.hex_f2.Def_HaagDuality2D_QuasiLocal

noncomputable section

open scoped ComplexOrder Matrix InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace HaagDuality2D

/-! # The two-dimensional tensor network (arXiv:2509.23734v2, Sections 3.2–3.7)

`(H, Φ)` is a faithful ∗-representation of `A` on `H = ℂⁿ`, written as a unital ∗-homomorphism
`Φ : A → Mₙ(ℂ)`. `H*` carries the dual basis, in which the transpose `F^t` of an operator has the
transposed matrix; the dual representation is `Φ̄(x) = (Φ(J x))ᵀ` (Eq. (47)). Every Hilbert space
of the construction is a tensor product of copies of `H` and `H*`, so every operator is written as
a matrix indexed by functions assigning a basis index `Fin n` to each tensor factor:

* the physical space of a site is `H_x = H*_{left} ⊗ H*_{bottom} ⊗ H_{right} ⊗ H_{top}`
  (Eq. (69)), indexed by `Dir → Fin n`, so the site algebra is `M_{n⁴}` (`ι = Dir → Fin n`);
* `H_Λ = ⊗_{x ∈ Λ} H_x` is indexed by `Λ → Dir → Fin n`, `H_{∂Λ}` by `∂Λ → Fin n` (Eq. (70)).

An iterated coproduct paired with functionals is a convolution product of functionals:
`⟨f₁ ⊗ ⋯ ⊗ f_m, Δ^{(m-1)}(x)⟩ = (f₁ ⋆ ⋯ ⋆ f_m)(x)`, which is how `Φ_{∂x}` (Eq. (72)) and `Φ_{∂Λ}`
(Eq. (80)) are written entrywise. Inserting `Ψ(φ)` (`φ ∈ A*`) into the virtual ring of a matrix
product operator between two legs inserts `φ` at that place of the convolution product (Eqs. (50),
(51): `Tr(b(x) Ψ(f₁) ⋯ Ψ(f_m)) = ⟨f₁ ⋯ f_m, x⟩`).
-/

attribute [local instance] Classical.propDecidable

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

namespace CWHAPair

variable (P : CWHAPair A B) {n : ℕ} (Φ : A →⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ)

/-! ## Representations and matrix product operators -/

/-- Eq. (47): the dual ∗-representation `Φ̄(x) = (Φ ∘ J(x))^t`, as a matrix in the dual basis. -/
def Phibar (x : A) : Matrix (Fin n) (Fin n) ℂ := (Φ (P.J x))ᵀ

/-- Eq. (51), with the roles of `A` and `A*` exchanged: for `f ∈ A*`, `b(f)` is the element of
`Im Φ` with `Tr(b(f) Φ(x)) = ⟨f, x⟩` for all `x ∈ A` (unique because `Φ` is faithful). -/
def bOp (f : B) : Matrix (Fin n) (Fin n) ℂ :=
  Classical.epsilon fun M => M ∈ Set.range Φ ∧ ∀ x : A, (M * Φ x).trace = P.pair f x

/-- The convolution product `(f ⋆ g)(x) = ⟨f, x₍₁₎⟩ ⟨g, x₍₂₎⟩` of functionals on `A`. -/
def conv (f g : A →ₗ[ℂ] ℂ) : A →ₗ[ℂ] ℂ :=
  LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map f g ∘ₗ P.hA.comul

/-- `⟨f₁ ⊗ ⋯ ⊗ f_m, Δ^{(m-1)}(x)⟩ = ((f₁ ⋆ f₂) ⋆ ⋯) ⋆ f_m` (with `Δ^{(n+1)} = (Δ ⊗ Id^{⊗n}) ∘ Δ^{(n)}`
as in Section 3.1); the empty product is the counit. -/
def convList : List (A →ₗ[ℂ] ℂ) → A →ₗ[ℂ] ℂ
  | [] => P.hA.counit
  | f :: fs => fs.foldl P.conv f

/-- The functional `x ↦ Φ(x)_{ij}`. -/
def entryPhi (i j : Fin n) : A →ₗ[ℂ] ℂ :=
  Matrix.entryLinearMap ℂ ℂ i j ∘ₗ Φ.toAlgHom.toLinearMap

/-- The functional `x ↦ Φ̄(x)_{ij} = Φ(J x)_{ji}`. -/
def entryPhibar (i j : Fin n) : A →ₗ[ℂ] ℂ :=
  Matrix.entryLinearMap ℂ ℂ j i ∘ₗ Φ.toAlgHom.toLinearMap ∘ₗ P.J

/-- Matrix entry functional of the leg representation: `Φ̄` on a factor `H*`, `Φ` on `H`. -/
def legEntry (barred : Bool) (i j : Fin n) : A →ₗ[ℂ] ℂ :=
  if barred then P.entryPhibar Φ i j else entryPhi Φ i j

/-- The four leg functionals of `Φ_{∂x}` at the matrix entry `(p, q)`, in the anticlockwise
order left, bottom, right, top (Eqs. (72), (73)). -/
def siteFunctionals (p q : Dir → Fin n) : List (A →ₗ[ℂ] ℂ) :=
  [P.entryPhibar Φ (p 0) (q 0), P.entryPhibar Φ (p 1) (q 1),
    entryPhi Φ (p 2) (q 2), entryPhi Φ (p 3) (q 3)]

/-- Eq. (72): `Φ_{∂x}(y) = (Φ̄ ⊗ Φ̄ ⊗ Φ ⊗ Φ)(Δ^{(3)}(y))` on `H_x = H* ⊗ H* ⊗ H ⊗ H`
(left, bottom, right, top). -/
def PhiSite (y : A) : Matrix (Dir → Fin n) (Dir → Fin n) ℂ :=
  fun p q => P.convList (P.siteFunctionals Φ p q) y

/-- `Φ_{∂x}(y)` with `Ψ(φ)` inserted into the virtual ring at position `k` (`k = 1`: between the
left and bottom legs, `2`: bottom/right, `3`: right/top, `4`: top/left). -/
def PhiSiteIns (k : ℕ) (φ : B) (y : A) : Matrix (Dir → Fin n) (Dir → Fin n) ℂ :=
  fun p q => P.convList ((P.siteFunctionals Φ p q).insertIdx k (P.pair φ)) y

/-- Eq. (80): `Φ_{∂Λ}(y) = (⊗_{∂←Λ} Φ̄ ⊗ ⊗_{∂→Λ} Φ)(Δ^{(|∂Λ|-1)}(y))`, the coproduct factors
taken in the anticlockwise order of `traversal Λ`. -/
def PhiBdry (Λ : Finset Site) (y : A) : Matrix (bdry Λ → Fin n) (bdry Λ → Fin n) ℂ :=
  fun β β' => P.convList ((traversal Λ).filterMap fun e =>
    if h : e ∈ bdry Λ then
      some (P.legEntry Φ (decide (e ∈ bdryOut Λ)) (β ⟨e, h⟩) (β' ⟨e, h⟩))
    else none) y

/-! ## Single-site tensors (Eqs. (71), (73)) -/

/-- `b(ω)`. -/
def bomega : Matrix (Fin n) (Fin n) ℂ := P.bOp Φ P.omega

/-- Eq. (73): the four factors of `κ_{∂x}` (left, bottom, right, top), each as an operator on
`H` (the left and bottom factors enter `κ_{∂x}` transposed, acting on `H*`):
left `b(ω)^{1/4} Φ(ξ)^{1/4}`, bottom `b(ω)^{1/4} Φ(g)^{-1/4}`, right `b(ω)^{1/4} Φ(g)^{-1/4}`,
top `b(ω)^{1/4} Φ(ξ)^{1/4}`, with `g = ξ_L ξ_R⁻¹`. -/
def kappaFactor (d : Dir) : Matrix (Fin n) (Fin n) ℂ :=
  if d = 0 ∨ d = 3 then (P.bomega Φ) ^ ((1 / 4 : ℝ)) * (Φ P.xi) ^ ((1 / 4 : ℝ))
  else (P.bomega Φ) ^ ((1 / 4 : ℝ)) * (Φ P.gxi) ^ (-(1 / 4) : ℝ)

/-- Eq. (73): `κ_{∂x} = (b(ω)^{1/4}Φ(ξ)^{1/4})^t ⊗ (b(ω)^{1/4}Φ(g)^{-1/4})^t ⊗ b(ω)^{1/4}Φ(g)^{-1/4} ⊗
b(ω)^{1/4}Φ(ξ)^{1/4}` on `H_{∂x}`. -/
def kappaSite : Matrix (Dir → Fin n) (Dir → Fin n) ℂ :=
  fun p q => ∏ d : Dir,
    (if d = 0 ∨ d = 1 then (P.kappaFactor Φ d)ᵀ else P.kappaFactor Φ d) (p d) (q d)

/-- Eq. (71): `Γ_x = Φ_{∂x}(Ω) ∘ κ_{∂x} : H_{∂x} → H_x`. -/
def GammaSite : Matrix (Dir → Fin n) (Dir → Fin n) ℂ :=
  P.PhiSite Φ P.Omega * P.kappaSite Φ

/-! ## Networks on a finite region -/

/-- The contraction over a finite region `Λ` of site tensors `T x : H_{∂x} → H_x` with an
operator `w e` on every edge: on an interior edge `e`, `w e` contracts the leg at the head of
`e` (index `a`) with the leg at the tail of `e` (index `b`) through `(w e)_{ab}` (for
`w e = 1` this is `|Id_e⟩`); on `e ∈ ∂→Λ` the leg at the head is `w e` applied to the
boundary input, on `e ∈ ∂←Λ` the leg at the tail is `(w e)^t` applied to the boundary input.
The result is a map `H_{∂Λ} → H_Λ`. -/
def net (Λ : Finset Site) (T : Site → Matrix (Dir → Fin n) (Dir → Fin n) ℂ)
    (w : Edge → Matrix (Fin n) (Fin n) ℂ) : Matrix (Λ → Dir → Fin n) (bdry Λ → Fin n) ℂ :=
  fun p β => ∑ legs : Λ → Dir → Fin n,
    (∏ x : Λ, T x.1 (p x) (legs x)) *
    (∏ e : interior Λ,
      if h₁ : e.1.2 ∈ Λ then
        if h₂ : e.1.1 ∈ Λ then
          w e.1 (legs ⟨e.1.2, h₁⟩ (headDir e.1)) (legs ⟨e.1.1, h₂⟩ (tailDir e.1))
        else 0
      else 0) *
    (∏ e : bdry Λ,
      if h₁ : e.1.2 ∈ Λ then w e.1 (legs ⟨e.1.2, h₁⟩ (headDir e.1)) (β e)
      else if h₂ : e.1.1 ∈ Λ then w e.1 (β e) (legs ⟨e.1.1, h₂⟩ (tailDir e.1))
      else 0)

/-- Eq. (74): `Γ_Λ = ⊗_{x ∈ Λ} Γ_x ∘ (Id_{∂Λ} ⊗ ⊗_{e ∈ Λ°} |Id_e⟩) : H_{∂Λ} → H_Λ`. -/
def GammaReg (Λ : Finset Site) : Matrix (Λ → Dir → Fin n) (bdry Λ → Fin n) ℂ :=
  net Λ (fun _ => P.GammaSite Φ) (fun _ => 1)

/-- Eq. (77): the interior weights `κ̃_e = b(ω)^{1/2} Φ(g)^{1/2}` if `e` is the right-most edge
of a plaquette contained in `Λ`, and `κ̃_e = b(ω)^{1/2} Φ(ξ)^{1/2}` for every other `e ∈ Λ°`. -/
def kappa77 (Λ : Finset Site) (e : Edge) : Matrix (Fin n) (Fin n) ℂ :=
  if ∃ z : Site, plaq z ⊆ Λ ∧ e = siteEdge (z + (1, 0)) 3 then
    (P.bomega Φ) ^ ((1 / 2 : ℝ)) * (Φ P.gxi) ^ ((1 / 2 : ℝ))
  else (P.bomega Φ) ^ ((1 / 2 : ℝ)) * (Φ P.xi) ^ ((1 / 2 : ℝ))

/-- Remark 3.4.7: a valid boundary weight `κ̃_{∂Λ} = ⊗_{e ∈ ∂Λ} κ̃_e`: positive invertible
`κ̃_e` such that the network of the `Φ_{∂x}(Ω)` with `κ̃_e` on `∂Λ` and the weights (77) on `Λ°`
is `Γ_Λ` (Eqs. (75)–(77)). -/
def IsValidKappa (Λ : Finset Site) (κt : Edge → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ e ∈ bdry Λ, (κt e).PosDef) ∧
    net Λ (fun _ => P.PhiSite Φ P.Omega)
      (fun e => if e ∈ interior Λ then P.kappa77 Φ Λ e else κt e) = P.GammaReg Φ Λ

/-- The operator `κ̃_{∂Λ} = ⊗_{e ∈ ∂Λ} κ̃_e` on `H_{∂Λ}` (transposed on the factors `H*`,
`e ∈ ∂←Λ`). -/
def kappaOp (Λ : Finset Site) (κt : Edge → Matrix (Fin n) (Fin n) ℂ) :
    Matrix (bdry Λ → Fin n) (bdry Λ → Fin n) ℂ :=
  fun β β' => ∏ e : bdry Λ,
    (if e.1 ∈ bdryOut Λ then (κt e.1)ᵀ else κt e.1) (β e) (β' e)

/-- A chosen valid boundary weight (Remark 3.4.7; any valid choice may be used). -/
def kappaChoice (Λ : Finset Site) : Edge → Matrix (Fin n) (Fin n) ℂ :=
  Classical.epsilon (P.IsValidKappa Φ Λ)

/-- Definition 3.5.1: the transfer operator `ρ_{∂Λ} = Γ_Λ† ∘ Γ_Λ`. -/
def rho (Λ : Finset Site) : Matrix (bdry Λ → Fin n) (bdry Λ → Fin n) ℂ :=
  (P.GammaReg Φ Λ)ᴴ * P.GammaReg Φ Λ

/-- Eq. (86): `Q_Λ = Γ_Λ ∘ κ̃_{∂Λ}^{-2} ∘ Γ_Λ†`. -/
def QTN (Λ : Finset Site) : LocalAlg (Dir → Fin n) Λ :=
  P.GammaReg Φ Λ * ((kappaOp Λ (P.kappaChoice Φ Λ))⁻¹) ^ 2 * (P.GammaReg Φ Λ)ᴴ

/-- Theorem 3.6.1: the interaction `Θ(Σ) = Id - Q_Σ` if `Σ` is a plaquette, `0` otherwise. -/
def Theta : Interaction (Dir → Fin n) :=
  fun X => if IsPlaquette X then 1 - P.QTN Φ X else 0

/-- Corollary 3.7.3: `ω_{Λ,X}(O) = ⟨Γ_Λ(X), O Γ_Λ(X)⟩` for `O ∈ End H_Λ`. -/
def omegaLX (Λ : Finset Site) (X : EuclideanSpace ℂ (bdry Λ → Fin n))
    (O : LocalAlg (Dir → Fin n) Λ) : ℂ :=
  ⟪Matrix.toEuclideanLin (P.GammaReg Φ Λ) X,
    Matrix.toEuclideanLin O (Matrix.toEuclideanLin (P.GammaReg Φ Λ) X)⟫_ℂ

/-! ## Single-plaquette networks (Lemma 3.4.6) -/

/-- The network on the plaquette `plaq z` of the bare tensors `Φ_{∂x}(Ω)`, with an operator
`w e` on each edge (identity on the eight outer legs unless `w` says otherwise) and an optional
insertion `ins x = some (k, φ)` of `Ψ(φ)` into the virtual ring of site `x` at position `k`. -/
def plaqNet (z : Site) (w : Edge → Matrix (Fin n) (Fin n) ℂ) (ins : Site → Option (ℕ × B)) :
    Matrix (plaq z → Dir → Fin n) (bdry (plaq z) → Fin n) ℂ :=
  net (plaq z)
    (fun x => match ins x with
      | none => P.PhiSite Φ P.Omega
      | some (k, φ) => P.PhiSiteIns Φ k φ P.Omega) w

end CWHAPair

/-- The four inner edges of the plaquette `plaq z` (`z` its lower-left site): top
`(z+(1,1) → z+(0,1))`, bottom `(z+(1,0) → z)`, left `(z+(0,1) → z)`, right `(z+(1,1) → z+(1,0))`. -/
def plaqTop (z : Site) : Edge := siteEdge (z + (0, 1)) 2
def plaqBottom (z : Site) : Edge := siteEdge z 2
def plaqLeft (z : Site) : Edge := siteEdge z 3
def plaqRight (z : Site) : Edge := siteEdge (z + (1, 0)) 3

/-- The edge weight equal to `K` on `e₀` and to the identity elsewhere. -/
def weightOn {n : ℕ} (e₀ : Edge) (K : Matrix (Fin n) (Fin n) ℂ) : Edge → Matrix (Fin n) (Fin n) ℂ :=
  fun e => if e = e₀ then K else 1

/-- The insertion of `Ψ(φ)` only at site `x₀`, position `k`. -/
def insAt {B : Type*} (x₀ : Site) (k : ℕ) (φ : B) : Site → Option (ℕ × B) :=
  fun x => if x = x₀ then some (k, φ) else none

end HaagDuality2D

end


