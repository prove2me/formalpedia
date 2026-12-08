-- Prove2me | Definitions.hex_6e.hex_57.Def_BipartiteQS_InfoGain_Basic
-- name    : BipartiteQS_InfoGain_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T14:23:24.029846+00:00
-- url     : https://prove2.me/theorems/6e574357-1e39-59e5-a7d2-2c6c35db5125
-- title:
--   Holevo χ, accessible information, Fannes' modulus μ(x) = min{−x log x, 1/e}, Fourier transforms and the ensemble E = ½E₀ + ½E₁ (§4.3.2)
-- statement:
--   All Hilbert spaces are finite-dimensional ($\mathbb C^K$ for a finite index type $K$) and logarithms are to base 2.
--
--   * **Fannes' modulus** (Lemma 0.6, Lemma 4.26): $\mu(x)=\min\{-x\log x,\tfrac1e\}$, as printed ($\mu(0)=0$).
--   * **Holevo quantity** of an ensemble $\{p_x,\rho_x\}$ (Theorem 0.4, p. xx): $\chi=S(\sum_xp_x\rho_x)-\sum_xp_xS(\rho_x)$, $S$ the von Neumann entropy in bits.
--   * $\operatorname{Tr}\rho\sigma$ (real part); for $\rho=|\psi\rangle\langle\psi|$ it is $\langle\psi|\sigma|\psi\rangle$.
--   * **Accessible information** (p. xx): for a measurement (POVM) $\{M_y\}$ with finitely many outcomes the label $X$ and outcome $Y$ have joint law $P(x,y)=p_x\operatorname{Tr}M_y\rho_x$ and $I(X;Y)=H(X)+H(Y)-H(XY)$ (Shannon, bits); `accessibleValues` is the set of these values over all measurements, and $I_{acc}=\max_MI(X;Y)$ is its greatest element.
--   * **Fourier transform** of a finite abelian group $G$ labelling the basis of $\mathbb C^G$, $d=|G|$: $U_{hg}=\chi_g(h)/\sqrt d$ for a bijection $g\mapsto\chi_g$ of $G$ onto its characters ($\mathbb Z_d$: the Fourier transform of dimension $d$; $\mathbb Z_2^n$: $H^{\otimes n}$).
--   * **Combined ensemble** (p. 151): $E=\tfrac12E_0+\tfrac12E_1=\{\tfrac1{2d},U_r|i\rangle\}_{i\in G,r\in\{0,1\}}$, $U_0=\mathbb 1$, $U_1=U$; its average state is $\tau=\mathbb 1/d$.
--   * The partial trace over the middle factor of $\alpha\otimes\beta\otimes\gamma$.
--
--   **Formalization Note** `holevoChi` is indexed by any finite type (the published `ShorEBAdditivity.holevoChi` is the same formula through a channel, indexed by `Fin n`); the definitions of chunk 11 (`BipartiteQS.Flower`) are drafts and cannot be imported, so the shared ones are redeclared here.
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Theorem 0.4, p. xx; Lemma 4.26, p. 150; §4.3.2, p. 151

import Mathlib
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_d2.hex_cd.Def_BipartiteQS_SquashedCont_Basic

/-!
# Holevo χ, accessible information, Fannes' modulus μ and the ensemble `E = ½E₀ + ½E₁`

Christandl, *The Structure of Bipartite Quantum States* (PhD thesis, 2006),
arXiv:quant-ph/0604183v1: Theorem 0.4 (p. xx, PDF 21: `χ`, `I_acc`), Lemma 0.6 (p. xxi: `μ`),
Lemma 4.26 (p. 150, PDF 177) and §4.3.2 (p. 151, PDF 178: the ensemble `E`).

Conventions (thesis pp. x, xviii): Hilbert spaces are `ℂ^d`, modelled by a finite index type;
logarithms are to base 2. The von Neumann entropy is the published `QAlgorithms.vnEntropy`
(bits, `0 log 0 = 0`), `|ψ⟩⟨ψ|` the published `QAlgorithms.pureDensity`, POVMs the published
`QAlgorithms.IsPOVM`, partial traces the published `QAlgorithms.traceLeft` (first factor) and
`QAlgorithms.traceRight` (second factor).
-/

noncomputable section

open scoped Matrix

namespace BipartiteQS.InfoGain

open QAlgorithms

/-- Holevo quantity of the ensemble `{p_x, ρ_x}` (Theorem 0.4, p. xx):
`χ = S(Σ_x p_x ρ_x) − Σ_x p_x S(ρ_x)`, entropies in bits. -/
def holevoChi {X K : Type*} [Fintype X] [Fintype K] [DecidableEq K]
    (p : X → ℝ) (ρ : X → Matrix K K ℂ) : ℝ :=
  vnEntropy (∑ x, (p x : ℂ) • ρ x) - ∑ x, p x * vnEntropy (ρ x)

/-- `Tr ρ σ` (real part); for `ρ = |ψ⟩⟨ψ|` this is `⟨ψ|σ|ψ⟩` (Lemma 4.26, p. 150). -/
def overlap {K : Type*} [Fintype K] (ρ σ : Matrix K K ℂ) : ℝ :=
  (ρ * σ).trace.re

/-- Shannon entropy in bits of a finitely supported weight vector,
`H(P) = −Σ_z P(z) log₂ P(z)` (`0 log 0 = 0`). -/
def shannonBits {Z : Type*} [Fintype Z] (P : Z → ℝ) : ℝ :=
  ∑ z, Real.negMulLog (P z) / Real.log 2

/-- `I(X;Y) = H(X) + H(Y) − H(XY)` for the label `X ~ p` of the ensemble `{p_x, ρ_x}` and the
outcome `Y` of the measurement `M`, with joint law `P(x, y) = p_x Tr(M_y ρ_x)` (real part). -/
def measuredMutualInfo {X K : Type*} [Fintype X] [Fintype K] {n : ℕ}
    (p : X → ℝ) (ρ : X → Matrix K K ℂ) (M : Fin n → Matrix K K ℂ) : ℝ :=
  let P : X × Fin n → ℝ := fun xy => p xy.1 * (M xy.2 * ρ xy.1).trace.re
  shannonBits (fun x => ∑ y, P (x, y)) + shannonBits (fun y => ∑ x, P (x, y)) - shannonBits P

/-- The values `I(X;Y)` over all measurements (POVMs with any finite number of outcomes) on the
ensemble `{p_x, ρ_x}`. `I_acc = max_M I(X;Y)` (Theorem 0.4, p. xx) is the greatest element;
`I_acc ≤ b` is the statement that every element is `≤ b`. -/
def accessibleValues {X K : Type*} [Fintype X] [Fintype K] [DecidableEq K]
    (p : X → ℝ) (ρ : X → Matrix K K ℂ) : Set ℝ :=
  {v | ∃ (n : ℕ) (M : Fin n → Matrix K K ℂ), IsPOVM M ∧ v = measuredMutualInfo p ρ M}

/-- §4.3.2, p. 151 (and Lemma 4.22, p. 144): `U` is a Fourier transform of the finite abelian
group `G` labelling the computational basis: there is a bijection `g ↦ χ_g` of `G` onto its
characters with `U|g⟩ = |G|^{-1/2} Σ_h χ_g(h)|h⟩`, i.e. `U h g = χ_g(h)/√|G|`. For `G = ZMod d`,
`χ_g(h) = e^{2πi gh/d}` gives the Fourier transform of dimension `d`; for `G = (ZMod 2)^n`,
`χ_g(h) = (−1)^{g·h}` gives `H^{⊗n}`. The bijection need not be a group isomorphism. -/
def IsFourierTransform {G : Type*} [AddCommGroup G] [Fintype G] (U : Matrix G G ℂ) : Prop :=
  ∃ e : G ≃ AddChar G ℂ, ∀ h g : G,
    U h g = e g h / ((Real.sqrt (Fintype.card G) : ℝ) : ℂ)

/-- The projector `|i⟩⟨i|` onto a computational basis vector. -/
def ketBra {G : Type*} [DecidableEq G] (i : G) : Matrix G G ℂ := Matrix.single i i 1

/-- `U_r` with `U_0 = 𝟙`, `U_1 = U` (p. 151). -/
def unitaryJ {G : Type*} [DecidableEq G] (U : Matrix G G ℂ) (r : Fin 2) : Matrix G G ℂ :=
  if r = 0 then 1 else U

/-- The states `U_r|i⟩⟨i|U_r†` of the combined ensemble `E = ½E₀ + ½E₁ = {1/(2d), U_r|i⟩}`
(p. 151), labelled by `(i, r) ∈ G × {0,1}`. -/
def mixedEnsembleState {G : Type*} [Fintype G] [DecidableEq G] (U : Matrix G G ℂ)
    (x : G × Fin 2) : Matrix G G ℂ :=
  unitaryJ U x.2 * ketBra x.1 * (unitaryJ U x.2)ᴴ

/-- The uniform weights `1/(2d)` of `E = ½E₀ + ½E₁` (p. 151), `d = |G|`. -/
def mixedEnsembleWeight (G : Type*) [Fintype G] (_ : G × Fin 2) : ℝ :=
  1 / (2 * (Fintype.card G : ℝ))

/-- The maximally mixed state `τ = 𝟙/d`, the average state of `E` (p. 151). -/
def maxMixed (G : Type*) [Fintype G] [DecidableEq G] : Matrix G G ℂ :=
  (1 / (Fintype.card G : ℂ)) • (1 : Matrix G G ℂ)

/-- Partial trace over the middle factor of `α ⊗ (β ⊗ γ)`:
`(Tr_β M)_{(a,c),(a',c')} = Σ_b M_{(a,(b,c)),(a',(b,c'))}` (used for `ρ^{AE} = Tr_{S̃} ρ^{AS̃E}`). -/
def traceMid {α β γ : Type*} [Fintype β] (M : Matrix (α × (β × γ)) (α × (β × γ)) ℂ) :
    Matrix (α × γ) (α × γ) ℂ :=
  Matrix.of fun p q => ∑ b, M (p.1, (b, p.2)) (q.1, (b, q.2))

/-! ### Sanity checks -/

example : BipartiteQS.SquashedCont.fannesMu 0 = 0 := by simp [BipartiteQS.SquashedCont.fannesMu, (Real.exp_pos 1).le]

example {G : Type} [DecidableEq G] (U : Matrix G G ℂ) : unitaryJ U 0 = 1 := by
  simp [unitaryJ]

end BipartiteQS.InfoGain


