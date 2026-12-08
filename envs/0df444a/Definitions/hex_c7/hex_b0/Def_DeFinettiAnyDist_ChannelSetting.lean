-- Prove2me | Definitions.hex_c7.hex_b0.Def_DeFinettiAnyDist_ChannelSetting
-- name    : DeFinettiAnyDist_ChannelSetting
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:44.587106+00:00
-- url     : https://prove2.me/theorems/c7b0fc06-beda-5c58-a2f9-0f37d1f3d7af
-- title:
--   Section 5 objects: $\mathcal P_{ABE}(\tau_A)$ and measure (98), $K_{A^m}$, $a_{nk}$, $L_j$, $\eta_{nkr}$, $\delta_{kr}$, $N_{kr}$, symmetric purifications, Choi completion, bounds (8), (10)
-- statement:
--   Objects of Sections 5.2–5.3 (pp. 22–35). $A=\mathbb C^{d_A}$, $B=\mathbb C^{d_B}$, $E\simeq AB$, $R=BE$, and the joint system $ABE=AR$.
--
--   * $\mathcal P_{ABE}(\tau_A)=\{\hat\phi:\operatorname{Tr}_{BE}\hat\phi=\tau_A\}$ (96). Integrals over it are defined by (98): $\int f(\hat\phi)\,d\hat\phi=\int_{U(BE)}f((\mathbb 1_A\otimes U)\hat\phi_0(\mathbb 1_A\otimes U)^\dagger)\,dU$ for a fixed $\hat\phi_0\in\mathcal P_{ABE}(\tau_A)$.
--   * $K_{A^m}=(\operatorname{Tr}_{R^m}P^{(m)}_{\mathrm{sym}})^{-1}$, with $P^{(m)}_{\mathrm{sym}}$ the projector onto $\operatorname{Sym}^m(AR)$ (Lemmas 4, 6).
--   * For a fixed $\hat\psi\in\mathcal P_{ABE}(\tau_A)$: $F_{\hat\phi}=|\langle\hat\phi|\hat\psi\rangle|^2$; $a_{nk}=\int F_{\hat\phi}^{\,n-k}d\hat\phi$ (102); $L_j=\frac{d_A^k}{a_{nk}}\int F_{\hat\phi}^{\,n-k}\operatorname{Tr}_{(BE)^k}[\Pi^{(k)}_{\hat\phi,j}\hat\psi^{\otimes k}]\,d\hat\phi$ (103); $L_{>r}=\sum_{j=r+1}^kL_j$ ($L_{>k}=0$); $\eta_{nkr}=(1+2d_k\|L_{>r}\|_\infty)^{-1}$ with $d_k=\dim\operatorname{Sym}^k(ABE)$ (123).
--   * $\delta_{kr}=\operatorname{Tr}[(\mathbb 1-P^{(k,r)}_{\hat\phi})\omega^{(k)}]$ and $N_{kr}=\sum_{j=0}^{\min\{2r,k\}}\binom kj(d_A^2-1)^j$ (143).
--   * $\operatorname{Tr}_{E^m}$ maps operators on $(ABE)^m$ to operators on $(AB)^m$. A symmetric purification of the Choi state $J^{(n)}$ is a unit vector $|\Psi^{(n)}\rangle\in\operatorname{Sym}^n(ABE)$ with $\operatorname{Tr}_{E^n}\Psi^{(n)}=J^{(n)}$, the Choi state regarded on $(A'B)^n$.
--   * $|\theta\rangle_{AR}=\sum_{i=1}^{d_A}|i\rangle_A|i\rangle_R$ for $d_A\le d_R$ (Lemma 4).
--   * $c_\rho=1/(d_A\|\rho_A\|_\infty)$ and $\hat\rho_{AB}=c_\rho\rho_{AB}+(\tau_A-c_\rho\rho_A)\otimes\tau_B$ (Lemma 3).
--   * The error bounds of Theorems 2 and 3:
--     * (8): $\frac{d_A^2d_B^2k}n+2d_Ak\sqrt{\frac{d_A^2d_B^2-1}{n+d_A^2d_B^2-1}}+\frac{d_A^2k^2}{n+d_A^2d_B^2-1}$;
--     * (10): $4(n+1)^{3d_A^2d_B^2/2-1}\exp[-\frac{r+1}2\ln\frac{nr^2}{2d_A^4k^3}]$.
--
--   **Formalization Note** The measure $d\hat\phi$, $a_{nk}$, $L_j$ and $\eta_{nkr}$ take the Haar measure on $U(BE)$, the reference $\hat\phi_0$ and the fixed $\hat\psi$ as arguments. The paper shows that they do not depend on these choices, and every statement quantifies over all of them. $\|\cdot\|_\infty$ is the operator norm (Schatten $\infty$-norm). The exponent in (10) is real, and the logarithm is natural. The $|i\rangle_R$ in $|\theta\rangle$ are the first $d_A$ basis vectors of $R$.
-- source:
--   Ye, Bergh, Datta, Quantum de Finetti theorems for states and channels in any distance measure, arXiv:2609.40343v1, Section 5.2-5.3, Eqs. (76), (96)-(103), (110), (123), (143), pp. 22-35

import Mathlib
import Definitions.hex_58.hex_b8.Def_WHMultiplicativity_schattenNorm
import Definitions.hex_ef.hex_3e.Def_DeFinettiAnyDist_Basic
import Definitions.hex_1d.hex_4b.Def_DeFinettiAnyDist_AlmostIID
import Definitions.hex_d6.hex_7f.Def_DeFinettiAnyDist_Channels

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder ENNReal

namespace DeFinettiAnyDist

/-!
# The channel setting of Sections 5.2-5.3: purifications of `τ_A`, `K_{A^m}`, `a_{nk}`, `L_j`

arXiv:2609.40343v1, Section 5.2-5.3, pp. 22-31 and 35, Eqs. (76), (96)-(103), (110), (123), (143).

Systems: `A`, a purifying/reference system `R` (in Section 5, `R = BE` with `E ≃ AB`, i.e.
`R = B × (A × B)`); the joint system `AR = ABE` is indexed by `A × R`.

* `𝒫_{ABE}(τ_A)`: pure states of `AR` whose `A`-marginal is `τ_A` (Eq. (96), `IsPurifTau`).
* `(𝟙_A ⊗ U_R)|φ̂_0⟩` (`liftU`); integrals over `𝒫_{ABE}(τ_A)` are defined by Eq. (98),
  `∫ f(φ̂) dφ̂ := ∫_{U(BE)} f((𝟙 ⊗ U)φ̂_0(𝟙 ⊗ U)†) dU`, for a fixed `φ̂_0 ∈ 𝒫_{ABE}(τ_A)` and the
  Haar measure `dU`; the definitions below take `dU` and `φ̂_0` as parameters.
* `K_{A^m} = (Tr_{R^m} P^{(m)}_sym)^{-1}` with `P^{(m)}_sym` the projector onto `Sym^m(AR)` (`KOp`).
* `F_φ̂ = |⟨φ̂|ψ̂⟩|²` (`fid`), `a_{nk} = ∫ F_φ̂^{n-k} dφ̂` (Eq. (102), `aCoef`),
  `L_j = (d_A^k / a_{nk}) ∫ F_φ̂^{n-k} Tr_{(BE)^k}[Π^{(k)}_{φ̂,j} ψ̂^{⊗k}] dφ̂` (Eq. (103), `LCoef`),
  for a fixed `ψ̂ ∈ 𝒫_{ABE}(τ_A)`.
* `L_{>r} = Σ_{j=r+1}^{k} L_j` (`LGt`, `L_{>k} = 0`), `η_{nkr} = (1 + 2 d_k ‖L_{>r}‖_∞)^{-1}`
  (Eq. (123), `etaCoef`), `d_k = dim Sym^k(ABE)`.
* `δ_{kr} = Tr[(𝟙 - P^{(k,r)}_φ̂) ω]` and `N_{kr} = Σ_{j=0}^{min(2r,k)} C(k,j)(d_A² - 1)^j`
  (Eq. (143)).
* `Tr_{E^m}` on `(ABE)^m` (`trE`) and symmetric purifications of a Choi state (`IsSymPurif`).
* `|θ⟩_{AR}` of Lemma 4 (`thetaVec`); the cost `c_ρ` and completion `ρ̂_{AB}` of Lemma 3
  (`choiCost`, `choiCompletion`).
* The error bounds (8) and (10) of Theorems 2 and 3 (`stdChanBound`, `expChanBound`).
-/

variable {A B R : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype R] [DecidableEq R]

/-- `|θ⟩_{AR} = Σ_{i=1}^{d_A} |i⟩_A |i⟩_R` (unnormalized, Lemma 4), for `d_A ≤ d_R` with the fixed
bases `{|i⟩_A}`, `{|i⟩_R}` (`|i⟩_R` the `i`-th basis vector of `R`). -/
def thetaVec (dA dR : ℕ) : Fin dA × Fin dR → ℂ :=
  fun p => if (p.1 : ℕ) = (p.2 : ℕ) then 1 else 0

/-- The completion cost `c_ρ = 1/(d_A ‖ρ_A‖_∞)` of Lemma 3, `ρ_A = Tr_B ρ_{AB}`, `‖·‖_∞` the operator
norm. -/
noncomputable def choiCost (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  1 / ((Fintype.card A : ℝ) * WHMultiplicativity.schattenNorm ⊤ (ptraceR ρ))

/-- The single-copy Choi completion `ρ̂_{AB} = c_ρ ρ_{AB} + (τ_A - c_ρ ρ_A) ⊗ τ_B` of Lemma 3. -/
noncomputable def choiCompletion (ρ : Matrix (A × B) (A × B) ℂ) : Matrix (A × B) (A × B) ℂ :=
  ((choiCost ρ : ℝ) : ℂ) • ρ + (tau A - ((choiCost ρ : ℝ) : ℂ) • ptraceR ρ) ⊗ₖ tau B

/-- The error bound (8) of Theorem 2:
`d_A²d_B²k/n + 2 d_A k √((d_A²d_B² - 1)/(n + d_A²d_B² - 1)) + d_A²k²/(n + d_A²d_B² - 1)`
(real arithmetic). -/
noncomputable def stdChanBound (dA dB n k : ℕ) : ℝ :=
  (dA : ℝ) ^ 2 * (dB : ℝ) ^ 2 * k / n +
    2 * dA * k * Real.sqrt (((dA : ℝ) ^ 2 * (dB : ℝ) ^ 2 - 1) / (n + (dA : ℝ) ^ 2 * (dB : ℝ) ^ 2 - 1)) +
    (dA : ℝ) ^ 2 * (k : ℝ) ^ 2 / (n + (dA : ℝ) ^ 2 * (dB : ℝ) ^ 2 - 1)

/-- The error bound (10) of Theorem 3:
`4 (n + 1)^{3 d_A² d_B²/2 - 1} exp[-((r + 1)/2) ln(n r²/(2 d_A⁴ k³))]` (real exponent, natural log). -/
noncomputable def expChanBound (dA dB n k r : ℕ) : ℝ :=
  4 * ((n : ℝ) + 1) ^ (3 * (dA : ℝ) ^ 2 * (dB : ℝ) ^ 2 / 2 - 1) *
    Real.exp (-(((r : ℝ) + 1) / 2) * Real.log ((n : ℝ) * (r : ℝ) ^ 2 / (2 * (dA : ℝ) ^ 4 * (k : ℝ) ^ 3)))

/-- `φ̂ ∈ 𝒫_{ABE}(τ_A)` (Eq. (96)): a unit vector of `AR` with `Tr_R |φ̂⟩⟨φ̂| = τ_A`. -/
def IsPurifTau (φ : A × R → ℂ) : Prop :=
  IsUnitVec φ ∧ ptraceR (proj φ) = tau A

/-- `(𝟙_A ⊗ U_R)|φ̂_0⟩` (Eq. (97)). -/
def liftU (U : Matrix.unitaryGroup R ℂ) (φ0 : A × R → ℂ) : A × R → ℂ :=
  ((1 : Matrix A A ℂ) ⊗ₖ (U : Matrix R R ℂ)) *ᵥ φ0

/-- `K_{A^m} = (Tr_{R^m} P^{(m)}_sym)^{-1}`, `P^{(m)}_sym` the projector onto `Sym^m(AR)`
(Lemmas 4 and 6). -/
noncomputable def KOp (A R : Type*) [Fintype A] [DecidableEq A] [Fintype R] [DecidableEq R]
    (m : ℕ) : Matrix (Fin m → A) (Fin m → A) ℂ :=
  (ptraceSitesR (symProj (A × R) m))⁻¹

/-- `F_φ̂ = |⟨φ̂|ψ̂⟩|²`. -/
noncomputable def fid (ψ φ : A × R → ℂ) : ℝ :=
  ‖star φ ⬝ᵥ ψ‖ ^ 2

/-- `a_{nk} = ∫_{𝒫_{ABE}(τ_A)} F_φ̂^{n-k} dφ̂` (Eq. (102)), the integral over `𝒫_{ABE}(τ_A)` taken
as in Eq. (98) with Haar measure `μU` on `U(R)` and reference purification `φ0`. -/
noncomputable def aCoef (μU : Measure (Matrix.unitaryGroup R ℂ)) (φ0 ψ : A × R → ℂ) (n k : ℕ) : ℝ :=
  ∫ U, fid ψ (liftU U φ0) ^ (n - k) ∂μU

/-- `L_j = (d_A^k / a_{nk}) ∫_{𝒫_{ABE}(τ_A)} F_φ̂^{n-k} Tr_{(BE)^k}[Π^{(k)}_{φ̂,j} ψ̂^{⊗k}] dφ̂`
(Eq. (103)), an operator on `A^k`. -/
noncomputable def LCoef (μU : Measure (Matrix.unitaryGroup R ℂ)) (φ0 ψ : A × R → ℂ) (n k j : ℕ) :
    Matrix (Fin k → A) (Fin k → A) ℂ :=
  (((Fintype.card A : ℂ) ^ k) / (aCoef μU φ0 ψ n k : ℂ)) •
    matInt μU (fun U => ((fid ψ (liftU U φ0) ^ (n - k) : ℝ) : ℂ) •
      ptraceSitesR (defectProj k j (liftU U φ0) * tpow k (proj ψ)))

/-- `L_{>r} = Σ_{j=r+1}^{k} L_j` (Eq. (123)); `L_{>k} = 0`. -/
noncomputable def LGt (μU : Measure (Matrix.unitaryGroup R ℂ)) (φ0 ψ : A × R → ℂ) (n k r : ℕ) :
    Matrix (Fin k → A) (Fin k → A) ℂ :=
  ∑ j ∈ Finset.Ioc r k, LCoef μU φ0 ψ n k j

/-- `η_{nkr} = (1 + 2 d_k ‖L_{>r}‖_∞)^{-1}` (Eq. (123)), `d_k = dim Sym^k(AR)`, `‖·‖_∞` the operator
norm (Schatten `∞`-norm). -/
noncomputable def etaCoef (μU : Measure (Matrix.unitaryGroup R ℂ)) (φ0 ψ : A × R → ℂ) (n k r : ℕ) :
    ℝ :=
  (1 + 2 * (symDim (Fintype.card (A × R)) k : ℝ) *
    WHMultiplicativity.schattenNorm ⊤ (LGt μU φ0 ψ n k r))⁻¹

/-- `δ_{kr} = Tr[(𝟙 - P^{(k,r)}_φ̂) ω^{(k)}]` (Eq. (143)), the discarded mass. -/
noncomputable def deltaMass {α : Type*} [Fintype α] [DecidableEq α] (k r : ℕ) (φ : α → ℂ)
    (ω : Matrix (Fin k → α) (Fin k → α) ℂ) : ℝ :=
  (((1 : Matrix (Fin k → α) (Fin k → α) ℂ) - almostProj k r φ) * ω).trace.re

/-- `N_{kr} = Σ_{j=0}^{min(2r,k)} C(k,j)(d_A² - 1)^j` (Eq. (143)). -/
def NCoef (dA k r : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (min (2 * r) k + 1), Nat.choose k j * (dA ^ 2 - 1) ^ j

/-- `Tr_{E^m}` on `(ABE)^{⊗m}` (index `A × (B × E)` per site), giving an operator on `(AB)^{⊗m}`. -/
def trE {E : Type*} [Fintype E] {m : ℕ}
    (M : Matrix (Fin m → A × (B × E)) (Fin m → A × (B × E)) ℂ) :
    Matrix (Fin m → A × B) (Fin m → A × B) ℂ :=
  ptraceSitesR (Matrix.reindex ((Equiv.refl (Fin m)).arrowCongr (Equiv.prodAssoc A B E).symm)
    ((Equiv.refl (Fin m)).arrowCongr (Equiv.prodAssoc A B E).symm) M)

/-- `|Ψ^{(n)}⟩ ∈ Sym^n(ABE)` is a symmetric purification of the Choi state `J^{(n)}` of `𝒩^{(n)}`,
with `E = A × B` (`E ≃ AB`): a symmetric unit vector with `Tr_{E^n} Ψ^{(n)} = J^{(n)}`, the Choi
state regarded on `(A'B)^n`. -/
def IsSymPurif {n : ℕ} (N : MatrixMap (Fin n → A) (Fin n → B) ℂ)
    (Ψ : (Fin n → A × (B × (A × B))) → ℂ) : Prop :=
  IsUnitVec Ψ ∧ IsSymVec Ψ ∧ trE (proj Ψ) = choiSites N

end DeFinettiAnyDist


