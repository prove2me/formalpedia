-- Prove2me | Definitions.hex_f4.hex_e0.Def_QCapStrongConverse_Channels
-- name    : QCapStrongConverse_Channels
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:05:30.19875+00:00
-- url     : https://prove2.me/theorems/f4e0ecd3-ff72-5843-b640-efcdb2a5ea11
-- title:
--   Channels in Stinespring form, tensor powers, $Q^{(1)}, C^{(1)}, Q^{(1)}_\alpha, C^{(1)}_\alpha$, the regularized capacities, $P_i$, $\kappa$, $\varepsilon_q$, $\varepsilon_c$
-- statement:
--   * A channel $\mathcal N:A\to B$ is presented by an isometry $U:A\to B\otimes E$ (`Matrix (B × E) A ℂ`, $U^\dagger U=1$): $\mathcal N(\rho)=\mathrm{Tr}_E(U\rho U^\dagger)$, $\mathcal N^c(\rho)=\mathrm{Tr}_B(U\rho U^\dagger)$, $(\mathrm{id}_R\otimes\mathcal N)(\rho_{RA})$ with the reference first. $n$ uses: $A^n=$ `Fin n → A`, and $U^{\otimes n}$ (`tensorPow U n`) is the product isometry onto $B^n\otimes E^n=$ `(Fin n → B) × (Fin n → E)`.
--   * $P_i$ (`localProj U n i`) is $UU^\dagger$ on $B_iE_i$ and the identity on the other sites (pp. 6, 15).
--   * The canonical purification $|\psi^\rho\rangle=\sum_{r,a}(\sqrt\rho)_{ar}|r\rangle_R|a\rangle_A$ on $R=A$.
--   * $Q^{(1)}(\mathcal M)=\max_\rho[H(\mathcal M(\rho))-H(\mathcal M^c(\rho))]$ (2); $C^{(1)}(\mathcal M)=\max_{\{p_x,\rho^x\}}I(X:B)_\omega$, $\omega_{XB}=\sum_xp_x|x\rangle\langle x|\otimes\mathcal M(\rho^x)$ over finite ensembles (1); $Q^{(1)}_\alpha(\mathcal M)=\sup_{\rho_A}-\tilde H^\uparrow_\alpha(R|B)_{(\mathrm{id}\otimes\mathcal M)(\psi^\rho)}$ (4); $C^{(1)}_\alpha(\mathcal M)=\sup_{\{p_x,\rho^x\}}I_\alpha(X;B)_\omega$ (12).
--   * $Q(\mathcal N),C(\mathcal N),Q_\alpha(\mathcal N),C_\alpha(\mathcal N)$ (1), (2), (6), (12) as $\sup_{n\ge1}\frac1n(\cdot)$ of the one-shot quantities of $\mathcal N^{\otimes n}$.
--   * Finite families of pure inputs (`PureFamily`, $k\ge1$ unit vectors) and their Stinespring output vectors $U\varphi_x$ (80).
--   * $s_\alpha=(\alpha-1)/\alpha$; $\kappa=\sqrt{\dim B-1}+(\dim B)^{1/4}\sqrt{\dim E-1}$ (83); $\varepsilon_q(\alpha)=2\kappa s_\alpha\log[((\dim B)^2-1)((\dim E)^2-1)]+2h_2(2\kappa s_\alpha)$ (117); $\varepsilon_c(\alpha)=4\kappa s_\alpha\log((\dim B)^2-1)+2h_2(2\kappa s_\alpha)$ (118); the exponent formula $\sup_{\alpha>1}\frac{\alpha-1}{\alpha}[r-f(\alpha)]$ of (24)-(25) as a real supremum over $\alpha\in(1,\infty)$.
--
--   **Formalization Note** Every finite-dimensional channel has a Stinespring isometry, so statements quantify over $E$ and $U$; $\dim E$ is that of the given dilation (as in Lemmas 12, 13 and Proposition 14). The regularized quantities are suprema rather than limits: each one-shot quantity is superadditive under product inputs, so by Fekete's lemma the paper's limit exists and equals the supremum; for $Q_\alpha$, $C_\alpha$ this is stated as the milestones Eqs. (6)-(7) and (B3)-(B5). Every real supremum here is over a nonempty set (for $A$ nonempty) bounded by $\log_2$ of an output dimension; the exponent supremum is bounded by $r$ because $Q_\alpha,C_\alpha\ge0$. The values do not depend on the purification or on the dilation chosen. No published channel or capacity definition is reused: those found add conditions (a fixed dilation, natural logarithms, maximization over pure inputs only).
-- source:
--   Hao-Chung Cheng and Marco Tomamichel, No information transmission through quantum channels above capacity, arXiv:2609.08998v1, Eqs. (1)-(2), pp. 1-2; Eqs. (4), (6), (11)-(12), pp. 3-4; Sec. II C, p. 6; Eqs. (80), (83), pp. 15-16; Eqs. (117)-(118), p. 19

import Mathlib
import Definitions.hex_19.hex_db.Def_QCapStrongConverse_Basic

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace QCapStrongConverse

/-!
# Channels in Stinespring form, tensor powers, capacities and Rényi capacities

Cheng–Tomamichel, arXiv:2609.08998v1, Eqs. (1), (2), (4), (6), (11), (12), pp. 1–4; Sec. II C,
p. 6 (`U^{⊗n}`, `P_i`); Sec. IV, Eq. (83), p. 16 (`κ`); Sec. V, Eqs. (117)–(118), p. 19.

* A finite-dimensional channel `𝒩 : A → B` is presented by a Stinespring isometry
  `U : Matrix (B × E) A ℂ` with `Uᴴ U = 1`: `𝒩(ρ) = Tr_E(UρU†)`, `𝒩^c(ρ) = Tr_B(UρU†)`.
  Every finite-dimensional channel has such a presentation, so "for every channel" is "for every
  finite `E` and every isometry `U`"; `dim E` is the environment dimension of the given `U`.
* `n` uses: `Aⁿ = Fin n → A` etc.; `U^{⊗n}` is the product isometry on
  `(Fin n → B) × (Fin n → E)` (outputs and environments grouped, site `i` is coordinate `i`).
* `(id_R ⊗ 𝒩)(ψ_{RA})` uses the reference first. The canonical purification of `ρ_A` lives on
  `R = A` (the value of (4) does not depend on the purification, p. 3).
* `Q^{(1)}` (2), `C^{(1)}` (1), `Q^{(1)}_α` (4), `C^{(1)}_α` (12) are real suprema over density
  operators, resp. over finite ensembles `{p_x, ρ^x}` (labels `Fin k`); all these sets are bounded
  (by `log₂` of output dimensions) and nonempty for a channel with `A` nonempty.
* The regularized quantities `Q, C` (1)–(2) and `Q_α, C_α` (6), (12) are encoded as
  `⨆_{n ≥ 1} (1/n)(·)`. All four one-shot quantities are superadditive under product inputs, so by
  Fekete's lemma the paper's limits exist and equal these suprema; for `Q_α, C_α` the existence of
  the limit and its value are the milestones Eqs. (6)–(7) and (B3)–(B5).
-/

variable {A B E R : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R]

/-- `U : A → B ⊗ E` is an isometry, `U†U = 1`. -/
def IsIsometry (U : Matrix (B × E) A ℂ) : Prop :=
  Uᴴ * U = 1

/-- The Stinespring output `UρU†` on `B ⊗ E`. -/
def stineOut (U : Matrix (B × E) A ℂ) (ρ : Matrix A A ℂ) : Matrix (B × E) (B × E) ℂ :=
  U * ρ * Uᴴ

/-- The channel `𝒩(ρ) = Tr_E(UρU†)`. -/
def chan (U : Matrix (B × E) A ℂ) (ρ : Matrix A A ℂ) : Matrix B B ℂ :=
  ptraceRight (stineOut U ρ)

/-- The complementary channel `𝒩^c(ρ) = Tr_B(UρU†)`. -/
def compChan (U : Matrix (B × E) A ℂ) (ρ : Matrix A A ℂ) : Matrix E E ℂ :=
  ptraceLeft (stineOut U ρ)

/-- `(1_R ⊗ U) ρ_{RA} (1_R ⊗ U)†` on `R ⊗ (B ⊗ E)`. -/
def stineOutRef (U : Matrix (B × E) A ℂ) (ρ : Matrix (R × A) (R × A) ℂ) :
    Matrix (R × (B × E)) (R × (B × E)) ℂ :=
  ((1 : Matrix R R ℂ) ⊗ₖ U) * ρ * ((1 : Matrix R R ℂ) ⊗ₖ U)ᴴ

/-- `(id_R ⊗ 𝒩)(ρ_{RA})` on `R ⊗ B`. -/
def chanRef (U : Matrix (B × E) A ℂ) (ρ : Matrix (R × A) (R × A) ℂ) : Matrix (R × B) (R × B) ℂ :=
  ptraceThird (stineOutRef U ρ)

/-- The canonical purification `|ψ^ρ⟩ = Σ_{r,a} (√ρ)_{a r} |r⟩_R |a⟩_A` of `ρ_A`, with `R = A`;
`Tr_R |ψ^ρ⟩⟨ψ^ρ| = ρ` for every density operator `ρ`. -/
def canonPurif (ρ : Matrix A A ℂ) : Matrix (A × A) (A × A) ℂ :=
  ketbra (fun p : A × A => gpow ρ (1 / 2) p.2 p.1)

/-- The `n`-fold tensor power `U^{⊗n} : Aⁿ → Bⁿ ⊗ Eⁿ`, the Stinespring isometry of `𝒩^{⊗n}`. -/
def tensorPow (U : Matrix (B × E) A ℂ) (n : ℕ) :
    Matrix ((Fin n → B) × (Fin n → E)) (Fin n → A) ℂ :=
  fun be x => ∏ i, U (be.1 i, be.2 i) (x i)

/-- The local projection `P_i`: `UU†` on `B_iE_i`, identity on all other sites (p. 6, p. 15). -/
def localProj (U : Matrix (B × E) A ℂ) (n : ℕ) (i : Fin n) :
    Matrix ((Fin n → B) × (Fin n → E)) ((Fin n → B) × (Fin n → E)) ℂ :=
  fun x y => if (∀ j, j ≠ i → x.1 j = y.1 j ∧ x.2 j = y.2 j)
    then (U * Uᴴ) (x.1 i, x.2 i) (y.1 i, y.2 i) else 0

/-- Coherent information of the input `ρ`, `H(𝒩(ρ)) − H(𝒩^c(ρ))`. -/
def coherentInfo (U : Matrix (B × E) A ℂ) (ρ : Matrix A A ℂ) : ℝ :=
  vnEntropy (chan U ρ) - vnEntropy (compChan U ρ)

/-- `Q^{(1)}(𝒩) = max_ρ [H(𝒩(ρ)) − H(𝒩^c(ρ))]` (2), over all density operators `ρ_A`. -/
def Q1 (U : Matrix (B × E) A ℂ) : ℝ :=
  ⨆ ρ : {ρ : Matrix A A ℂ // IsDensity ρ}, coherentInfo U ρ.1

/-- A finite input ensemble `{p_x, ρ^x_A}_{x ∈ Fin k}` (probability vector and density operators). -/
structure Ensemble (A : Type*) [Fintype A] where
  /-- number of letters -/
  k : ℕ
  /-- probabilities -/
  p : Fin k → ℝ
  /-- input states -/
  ρ : Fin k → Matrix A A ℂ
  hp : IsProbVec p
  hρ : ∀ x, IsDensity (ρ x)

/-- The c-q channel output `ω_XB = Σ_x p_x |x⟩⟨x| ⊗ 𝒩(ρ^x_A)`. -/
def cqOut (U : Matrix (B × E) A ℂ) (e : Ensemble A) : Matrix (Fin e.k × B) (Fin e.k × B) ℂ :=
  cqState e.p (fun x => chan U (e.ρ x))

/-- The Holevo quantity `C^{(1)}(𝒩) = max_{{p_x, ρ^x}} I(X:B)_ω` (1), over all finite ensembles. -/
def C1 (U : Matrix (B × E) A ℂ) : ℝ :=
  ⨆ e : Ensemble A, mutualInfo (cqOut U e)

/-- Sandwiched Rényi coherent information (4),
`Q^{(1)}_α(𝒩) = sup_{ρ_A} inf_{σ_B} D̃_α((id_R ⊗ 𝒩)(ψ^ρ) ‖ I_R ⊗ σ_B) = sup_{ρ_A} −H̃↑_α(R|B)`. -/
def Q1alpha (U : Matrix (B × E) A ℂ) (α : ℝ) : ℝ :=
  ⨆ ρ : {ρ : Matrix A A ℂ // IsDensity ρ}, -condRenyiUp α (chanRef U (canonPurif ρ.1))

/-- Rényi Holevo quantity (12), `C^{(1)}_α(𝒩) = sup_{{p_x, ρ^x}} I_α(X;B)_ω`. -/
def C1alpha (U : Matrix (B × E) A ℂ) (α : ℝ) : ℝ :=
  ⨆ e : Ensemble A, renyiMutualInfo α (cqOut U e)

/-- Quantum capacity `Q(𝒩) = lim_n (1/n) Q^{(1)}(𝒩^{⊗n})` (2), encoded as `sup_{n ≥ 1}`. -/
def Qreg (U : Matrix (B × E) A ℂ) : ℝ :=
  ⨆ n : ℕ, Q1 (tensorPow U (n + 1)) / ((n : ℝ) + 1)

/-- Classical capacity `C(𝒩) = lim_n (1/n) C^{(1)}(𝒩^{⊗n})` (1), encoded as `sup_{n ≥ 1}`. -/
def Creg (U : Matrix (B × E) A ℂ) : ℝ :=
  ⨆ n : ℕ, C1 (tensorPow U (n + 1)) / ((n : ℝ) + 1)

/-- Rényi quantum capacity `Q_α(𝒩) = lim_n (1/n) Q^{(1)}_α(𝒩^{⊗n})` (6), encoded as `sup_{n ≥ 1}`
(the limit exists and equals it: milestone Eqs. (6)–(7)). -/
def Qalpha (U : Matrix (B × E) A ℂ) (α : ℝ) : ℝ :=
  ⨆ n : ℕ, Q1alpha (tensorPow U (n + 1)) α / ((n : ℝ) + 1)

/-- Rényi classical capacity `C_α(𝒩) = lim_n (1/n) C^{(1)}_α(𝒩^{⊗n})` (12), encoded as
`sup_{n ≥ 1}` (the limit exists and equals it: milestone Eqs. (B3)–(B5)). -/
def Calpha (U : Matrix (B × E) A ℂ) (α : ℝ) : ℝ :=
  ⨆ n : ℕ, C1alpha (tensorPow U (n + 1)) α / ((n : ℝ) + 1)

/-- A finite family of pure input states on `A`: `k ≥ 1` unit vectors `φ_x`, `x ∈ Fin k`
(the domain of the supremum in (16)). -/
def PureFamily (A : Type*) [Fintype A] : Type _ :=
  Σ k : ℕ, {φ : Fin k → A → ℂ // 0 < k ∧ ∀ x, IsUnitVec (φ x)}

/-- The Stinespring output vectors `U φ_x` on `B ⊗ E` of a family of input vectors, so that
`ω^x_BE = U ψ^x U†` with `ψ^x = |φ_x⟩⟨φ_x|` (Eq. (80)). -/
def famOut {k : ℕ} (U : Matrix (B × E) A ℂ) (φ : Fin k → A → ℂ) : Fin k → (B × E → ℂ) :=
  fun x => U *ᵥ φ x

/-- `s_α = (α − 1)/α`. -/
def sAlpha (α : ℝ) : ℝ :=
  (α - 1) / α

/-- `κ = √(dim B − 1) + (dim B)^{1/4} √(dim E − 1)` (83). -/
def kappa (dB dE : ℕ) : ℝ :=
  Real.sqrt ((dB : ℝ) - 1) + (dB : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt ((dE : ℝ) - 1)

/-- `ε_q(α) = 2κs_α log[((dim B)² − 1)((dim E)² − 1)] + 2h₂(2κs_α)` (117). -/
def epsQ (dB dE : ℕ) (α : ℝ) : ℝ :=
  2 * kappa dB dE * sAlpha α * Real.logb 2 ((((dB : ℝ) ^ 2 - 1)) * ((dE : ℝ) ^ 2 - 1))
    + 2 * binEntropy (2 * kappa dB dE * sAlpha α)

/-- `ε_c(α) = 4κs_α log((dim B)² − 1) + 2h₂(2κs_α)` (118). -/
def epsC (dB dE : ℕ) (α : ℝ) : ℝ :=
  4 * kappa dB dE * sAlpha α * Real.logb 2 ((dB : ℝ) ^ 2 - 1)
    + 2 * binEntropy (2 * kappa dB dE * sAlpha α)

/-- The strong-converse exponent formula `sup_{α > 1} ((α − 1)/α)[r − f(α)]` of (24)–(25), a real
supremum over `α ∈ (1, ∞)`. -/
def expFormula (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  ⨆ α : Set.Ioi (1 : ℝ), ((α.1 - 1) / α.1) * (r - f α.1)

end QCapStrongConverse


