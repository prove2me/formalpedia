-- Prove2me | Definitions.hex_9d.hex_b9.Def_KeylQIT_Coding_Capacities
-- name    : KeylQIT_Coding_Capacities
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T14:31:40.342335+00:00
-- url     : https://prove2.me/theorems/9db92aed-64c5-5aef-bdf6-51eb578f3113
-- title:
--   Entropies (bits), mutual information I(p, T) (6.21), Holevo quantity (6.25), one-shot capacity C_{c,1}, dense coding capacity C_e, entropy exchange and I(ρ, T) (6.26)–(6.27)
-- statement:
--   Definitions for Section 6.2 of Keyl, *Fundamentals of Quantum Information Theory*.
--
--   - `shannonEntropy p` $=-\sum_x p_x\log_2p_x$; `transitionProb T x y` $=T_{xy}$, the $x$-th diagonal entry of $T(\delta_y)$ for a classical channel $T:\mathcal C(Y)\to\mathcal C(X)$; `outputDist T p` $=q$, $q_y=\sum_xT_{xy}p_x$; `jointDist T p` $=P$, $P_{xy}=T_{xy}p_x$; `mutualInfo p T` $=I(p,T)=S(p)+S(q)-S(P)$ (6.21), p. 82.
--   - `IsDensity ρ`: $\rho\ge0$, $\operatorname{tr}\rho=1$. `vnEntropy ρ` $=S(\rho)=-\operatorname{tr}\rho\log_2\rho$. `schrodingerDual T ρ` $=T^*(\rho)$ with $\operatorname{tr}(T^*(\rho)A)=\operatorname{tr}(\rho T(A))$.
--   - `holevoQuantity T p ρ` $=S(\sum_jp_jT^*[\rho_j])-\sum_jp_jS(T^*[\rho_j])$, the bracket of (6.25).
--   - `productStates M ι`, `IsSeparableState M σ`: product states $\rho_1\otimes\dots\otimes\rho_M$ of $(\mathbb C^\iota)^{\otimes M}$ and their convex hull. `preparedState E z`: the state $A\mapsto(EA)(z)$ prepared by an encoding $E$ for the message $z$.
--   - `sepErrorDelta T M N`: $\inf\|ET^{\otimes M}D-\mathrm{Id}\|_{cb}$ over channels $E:\mathcal B(\mathcal H)^{\otimes M}\to\mathcal C_2^{\otimes N}$ preparing separable states and all channels $D:\mathcal C_2^{\otimes N}\to\mathcal B(\mathcal H)^{\otimes M}$; `oneShotClassicalCapacity T` $=C_{c,1}(T)$, the capacity (Definition 6.1.1) for this error quantity (p. 82).
--   - `maxEntExpect d X` $=\langle\Omega,X\Omega\rangle$, $\Omega=d^{-1/2}\sum_ke_k\otimes e_k$; `denseCodingMap T M N d E D`: the classical channel $f\mapsto(z\mapsto\langle\Omega,(E_zT^{\otimes M}\otimes\mathrm{Id})(Df)\Omega\rangle)$ of a dense coding protocol (Subsection 4.1.3, (4.12)); `eaErrorDelta`: the infimum of $\|F-\mathrm{Id}\|_{cb}$ over dense coding protocols with shared maximally entangled states of any size; `eaClassicalCapacity T` $=C_e(T)$ (p. 83).
--   - `purification ρ` $=\Psi=\sum_{ij}(\sqrt\rho)_{ij}e_i\otimes e_j$; `entropyExchange ρ T` $=S(\rho,T)=S[(T^*\otimes\mathrm{Id})(|\Psi\rangle\langle\Psi|)]$ (6.26); `quantumMutualInfo ρ T` $=I(\rho,T)=S(\rho)+S(T^*\rho)-S(\rho,T)$ (6.27), p. 83.
--
--   **Formalization Note.** Entropies are in bits (the capacity unit), computed with `Real.negMulLog` ($0\log0=0$) and the continuous functional calculus. $C_{c,1}$ is the book's alternative definition (Definition 6.1.1 with separable encodings) with unrestricted decodings: as printed, (6.23) uses a single use of $E:\mathcal B(\mathcal H)\to\mathcal C_2$, $D:\mathcal C_2\to\mathcal B(\mathcal H)$ and is at most 1 bit, which makes Theorem 6.2.2 false (see the correction there). The purification used for $S(\rho,T)$ has first reduced state $\rho$; the entropy does not depend on the choice of purification.
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Subsection 4.1.3, Equations (4.12), (6.21), (6.23), (6.25)–(6.27), Subsections 6.2.1–6.2.3, pp. 45–46, 81–83

import Definitions.hex_4c.hex_bd.Def_KeylQIT_Coding_Basic

open scoped Matrix Kronecker ENNReal NNReal ComplexOrder

/-!
# Entropies, mutual informations and the capacities of Section 6.2 (Keyl)

M. Keyl, *Fundamentals of Quantum Information Theory*, arXiv:quant-ph/0202122v1, Section 6.2
(pp. 81–83), Subsection 4.1.3 (dense coding, pp. 45–46) and Subsection 2.2.3 (separable states).

* Entropies are in **bits** (`log₂`), the unit of the capacities (cf. `log₂` in (6.5), (6.21)):
  `S(p) = −∑ p_x log₂ p_x`, `S(ρ) = −tr ρ log₂ ρ`, with `0 log 0 = 0` (`Real.negMulLog 0 = 0`).
* `T*` is the Schrödinger-picture dual of a Heisenberg channel `T`: `tr(T*(ρ) A) = tr(ρ T(A))`.
-/

noncomputable section

namespace KeylQIT.Coding

variable {ι X Y : Type*}

/-! ## Classical channels and Shannon's mutual information (Subsection 6.2.1) -/

/-- The **Shannon entropy** in bits, `S(p) = −∑_x p_x log₂ p_x` (p. 82). -/
def shannonEntropy [Fintype X] (p : X → ℝ) : ℝ :=
  (∑ x, Real.negMulLog (p x)) / Real.log 2

/-- The **transition probabilities** `T_xy` of a classical channel `T : C(Y) → C(X)`
(Subsections 3.2.3, 6.2.1): `(T f)(x) = ∑_y T_xy f(y)`, so `T_xy` is the `x`-th diagonal entry of
`T(δ_y)` (`δ_y` the indicator of `y`, a diagonal matrix unit). -/
def transitionProb [DecidableEq Y] (T : Matrix Y Y ℂ →ₗ[ℂ] Matrix X X ℂ) (x : X) (y : Y) : ℝ :=
  (T (Matrix.single y y 1) x x).re

/-- The output distribution `q = T*(p)`, `q_y = ∑_x T_xy p_x` (p. 82). -/
def outputDist [Fintype X] [DecidableEq Y] (T : Matrix Y Y ℂ →ₗ[ℂ] Matrix X X ℂ) (p : X → ℝ)
    (y : Y) : ℝ :=
  ∑ x, transitionProb T x y * p x

/-- The joint distribution `P_xy = T_xy p_x` on `X × Y` (p. 82). -/
def jointDist [DecidableEq Y] (T : Matrix Y Y ℂ →ₗ[ℂ] Matrix X X ℂ) (p : X → ℝ) (xy : X × Y) : ℝ :=
  transitionProb T xy.1 xy.2 * p xy.1

/-- The **mutual information** `I(p, T) = S(p) + S(q) − S(P)` (Eq. (6.21), p. 82) of an input
distribution `p ∈ C*(X)` and a classical channel `T : C(Y) → C(X)`. -/
def mutualInfo [Fintype X] [Fintype Y] [DecidableEq Y] (p : X → ℝ)
    (T : Matrix Y Y ℂ →ₗ[ℂ] Matrix X X ℂ) : ℝ :=
  shannonEntropy p + shannonEntropy (outputDist T p) - shannonEntropy (jointDist T p)

/-! ## States, entropies and the Schrödinger dual -/

/-- A **density operator** on `ℂ^ι`: positive with unit trace (states of `B(ℂ^ι)`, (2.1)). -/
def IsDensity [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The **von Neumann entropy** in bits, `S(ρ) = −tr(ρ log₂ ρ)`, computed by the continuous
functional calculus as `tr η(ρ) / ln 2` with `η(t) = −t ln t`. -/
def vnEntropy [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) : ℝ :=
  (Matrix.trace (cfc Real.negMulLog ρ)).re / Real.log 2

/-- The **Schrödinger-picture dual** `T*` of `T : B(ℂ^ι₁) → B(ℂ^ι₂)` (Heisenberg picture):
the unique matrix with `tr(T*(ρ) A) = tr(ρ T(A))` for all `A`, namely
`T*(ρ)_{ij} = tr(ρ T(|j⟩⟨i|))`. -/
def schrodingerDual {ι₁ ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₁]
    (T : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ) (ρ : Matrix ι₂ ι₂ ℂ) : Matrix ι₁ ι₁ ℂ :=
  fun i j => Matrix.trace (ρ * T (Matrix.single j i 1))

/-- The **Holevo quantity** of the ensemble `(p_j, ρ_j)_{j < n}` for the channel `T`:
`S(∑_j p_j T*[ρ_j]) − ∑_j p_j S(T*[ρ_j])`, the bracket of Eq. (6.25), p. 82. -/
def holevoQuantity [Fintype ι] [DecidableEq ι] {n : ℕ} (T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (p : Fin n → ℝ) (ρ : Fin n → Matrix ι ι ℂ) : ℝ :=
  vnEntropy (∑ j, (p j : ℂ) • schrodingerDual T (ρ j)) -
    ∑ j, p j * vnEntropy (schrodingerDual T (ρ j))

/-! ## Separable encodings and the one-shot classical capacity (Subsection 6.2.2) -/

/-- The **product states** `ρ₁ ⊗ ⋯ ⊗ ρ_M` of `(ℂ^ι)^{⊗M}`. -/
def productStates (M : ℕ) (ι : Type*) [Fintype ι] : Set (Matrix (Fin M → ι) (Fin M → ι) ℂ) :=
  {σ | ∃ ρ : Fin M → Matrix ι ι ℂ, (∀ k, IsDensity (ρ k)) ∧ σ = KeylQIT.Capacity.piKron ρ}

/-- A state of `(ℂ^ι)^{⊗M}` is **separable** (with respect to the `M` tensor factors) if it is a
convex combination of product states (Subsection 2.2.3; in finite dimension the convex hull is
closed). -/
def IsSeparableState (M : ℕ) [Fintype ι] (σ : Matrix (Fin M → ι) (Fin M → ι) ℂ) : Prop :=
  σ ∈ convexHull ℝ (productStates M ι)

/-- The state **prepared** by an encoding `E : B(K) → C(Z)` (Heisenberg picture) for the message
`z ∈ Z`: the density matrix `σ_z` with `tr(σ_z A) = (E A)(z)` for all `A ∈ B(K)`. -/
def preparedState {κ Z : Type*} [DecidableEq κ] (E : Matrix κ κ ℂ →ₗ[ℂ] Matrix Z Z ℂ) (z : Z) :
    Matrix κ κ ℂ :=
  fun i j => E (Matrix.single j i 1) z z

/-- The error quantity of Subsection 6.2.2 for `M` uses of `T : B(ℂ^ι) → B(ℂ^ι)` and `N` bits:
the infimum of `‖E T^{⊗M} D − Id‖_cb` over channels `E : B(ℂ^ι)^{⊗M} → C₂^{⊗N}` **which prepare
separable states** (every `preparedState E z` is separable with respect to the `M` factors) and
over all channels `D : C₂^{⊗N} → B(ℂ^ι)^{⊗M}` (decodings). -/
def sepErrorDelta [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (M N : ℕ) : ℝ≥0∞ :=
  ⨅ (E : Matrix (Fin M → ι) (Fin M → ι) ℂ →ₗ[ℂ] Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)
    (D : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ →ₗ[ℂ] Matrix (Fin M → ι) (Fin M → ι) ℂ)
    (_ : KeylQIT.Capacity.IsChannel (KeylQIT.Capacity.algPow ⊤ M) (KeylQIT.Capacity.algPow (KeylQIT.Capacity.classicalAlg 2) N) E)
    (_ : ∀ z, IsSeparableState M (preparedState E z))
    (_ : KeylQIT.Capacity.IsChannel (KeylQIT.Capacity.algPow (KeylQIT.Capacity.classicalAlg 2) N) (KeylQIT.Capacity.algPow ⊤ M) D),
    KeylQIT.Capacity.cbNorm (KeylQIT.Capacity.algPow (KeylQIT.Capacity.classicalAlg 2) N) (E ∘ₗ KeylQIT.Capacity.tensorPow M T ∘ₗ D - KeylQIT.Capacity.tensorPow N LinearMap.id)

/-- The **one-shot classical capacity** `C_{c,1}(T)` of a quantum channel `T : B(ℂ^ι) → B(ℂ^ι)`
(Subsection 6.2.2, p. 82), in the book's alternative form: Definition 6.1.1 for `𝔅 = C₂` with the
encodings restricted to those preparing separable states (Holevo's product-state capacity).
The decodings are unrestricted (see the correction recorded for Theorem 6.2.2). -/
def oneShotClassicalCapacity [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    ℝ≥0∞ :=
  capacityOf (sepErrorDelta T)

/-! ## Entanglement assisted capacity and quantum mutual information (Subsection 6.2.3) -/

/-- The expectation `⟨Ω, X Ω⟩` of an operator `X` on `ℂ^d ⊗ ℂ^d` in the maximally entangled
vector `Ω = d^{-1/2} ∑_k e_k ⊗ e_k`. -/
def maxEntExpect (d : ℕ) (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : ℂ :=
  (d : ℂ)⁻¹ * ∑ k : Fin d, ∑ l : Fin d, X (k, k) (l, l)

/-- The classical channel `C₂^{⊗N} → C₂^{⊗N}` (Heisenberg picture) of a **dense coding protocol**
(Subsection 4.1.3, Eq. (4.12)) through `M` uses of `T`: Alice and Bob share the maximally entangled
state `Ω` of `ℂ^d ⊗ ℂ^d`; for the message `z` Alice applies the channel `E z : B(ℂ^ι)^{⊗M} → B(ℂ^d)`
to her half and sends it through `T^{⊗M}`; Bob measures the observable
`D : C₂^{⊗N} → B((ℂ^ι)^{⊗M} ⊗ ℂ^d)` on the channel output and his half. The resulting map is
`f ↦ (z ↦ ⟨Ω, ((E z) T^{⊗M} ⊗ Id)(D f) Ω⟩)`, written through matrix units. -/
def denseCodingMap [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (M N d : ℕ)
    (E : (Fin N → Fin 2) → (Matrix (Fin M → ι) (Fin M → ι) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ))
    (D : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ →ₗ[ℂ]
      Matrix ((Fin M → ι) × Fin d) ((Fin M → ι) × Fin d) ℂ) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ →ₗ[ℂ] Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ where
  toFun f := ∑ a : Fin N → Fin 2, ∑ b : Fin N → Fin 2, f a b •
    Matrix.diagonal (fun z =>
      maxEntExpect d (KeylQIT.Capacity.ampliate d (E z ∘ₗ KeylQIT.Capacity.tensorPow M T) (D (Matrix.single a b 1))))
  map_add' f g := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- The error quantity of Subsection 6.2.3: Equation (6.2) with the encodings and decodings
replaced by dense coding protocols, i.e. the infimum of `‖F − Id‖_cb` over all dense coding
maps `F` (`denseCodingMap`) with a maximally entangled state of any size `d ≥ 1`, encoding
channels `E z : B(ℂ^ι)^{⊗M} → B(ℂ^d)` and decoding channels `D : C₂^{⊗N} → B((ℂ^ι)^{⊗M} ⊗ ℂ^d)`. -/
def eaErrorDelta [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (M N : ℕ) : ℝ≥0∞ :=
  ⨅ (d : ℕ) (_ : 0 < d)
    (E : (Fin N → Fin 2) → (Matrix (Fin M → ι) (Fin M → ι) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ))
    (D : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ →ₗ[ℂ]
      Matrix ((Fin M → ι) × Fin d) ((Fin M → ι) × Fin d) ℂ)
    (_ : ∀ z, KeylQIT.Capacity.IsChannel (KeylQIT.Capacity.algPow ⊤ M) ⊤ (E z))
    (_ : KeylQIT.Capacity.IsChannel (KeylQIT.Capacity.algPow (KeylQIT.Capacity.classicalAlg 2) N) ⊤ D),
    KeylQIT.Capacity.cbNorm (KeylQIT.Capacity.algPow (KeylQIT.Capacity.classicalAlg 2) N) (denseCodingMap T M N d E D - KeylQIT.Capacity.tensorPow N LinearMap.id)

/-- The **entanglement assisted classical capacity** `C_e(T)` (Subsection 6.2.3, p. 83):
Definition 6.1.1 for `𝔅 = C₂` with the error quantity of dense coding protocols. -/
def eaClassicalCapacity [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    ℝ≥0∞ :=
  capacityOf (eaErrorDelta T)

/-- The purification `Ψ = ∑_{i,j} (√ρ)_{ij} e_i ⊗ e_j ∈ ℂ^ι ⊗ ℂ^ι` of a density operator `ρ`;
tracing out the second factor of `|Ψ⟩⟨Ψ|` gives `√ρ (√ρ)* = ρ`. -/
def purification [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) : ι × ι → ℂ :=
  fun ij => cfc Real.sqrt ρ ij.1 ij.2

/-- The **entropy exchange** `S(ρ, T) = S[(T ⊗ Id)(|Ψ⟩⟨Ψ|)]` (Eq. (6.26), p. 83), with `T`
acting (in the Schrödinger picture, as `T*`) on the first factor of the purification `Ψ` of `ρ`:
the `(k, l)` block of `|Ψ⟩⟨Ψ|` is mapped by `T*`. -/
def entropyExchange [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ)
    (T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) : ℝ :=
  vnEntropy (fun (ik : ι × ι) (jl : ι × ι) =>
    schrodingerDual T
      (fun i j => purification ρ (i, ik.2) * star (purification ρ (j, jl.2))) ik.1 jl.1)

/-- The **quantum mutual information** `I(ρ, T) = S(ρ) + S(T*ρ) − S(ρ, T)` (Eq. (6.27), p. 83). -/
def quantumMutualInfo [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ)
    (T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) : ℝ :=
  vnEntropy ρ + vnEntropy (schrodingerDual T ρ) - entropyExchange ρ T

end KeylQIT.Coding


