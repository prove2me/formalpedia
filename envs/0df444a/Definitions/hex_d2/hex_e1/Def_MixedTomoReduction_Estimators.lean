-- Prove2me | Definitions.hex_d2.hex_e1.Def_MixedTomoReduction_Estimators
-- name    : MixedTomoReduction_Estimators
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:41.256525+00:00
-- url     : https://prove2.me/theorems/d2e192d9-0495-5385-9a9f-2fff4932e1da
-- title:
--   Hayashi's measurement, the GPS estimator, moment operators, unitary designs and the GKKT measurement
-- statement:
--   This module defines the pure-state tomography procedures and the objects of Sections 4 and 5.
--
--   1. **Hayashi's measurement** (Eq. (1), p. 6): on a state $\psi$ of $n$ registers of $\mathbb C^d$ it returns a unit vector $|v\rangle$ with law $d[n]\,\operatorname{tr}(|u\rangle\langle u|^{\otimes n}\psi)\,du$; `hayashiMean` is $\mathbf E_{|v\rangle}[F(v)]=\int d[n]\operatorname{tr}(|u\rangle\langle u|^{\otimes n}\psi)F(u)\,du$.
--   2. **The Grier–Pashayan–Schaeffer estimator** (Figure 3, p. 7) $\hat\sigma_v=\frac{d+n}{n}|v\rangle\langle v|-\frac1n I_d$.
--   3. A **mixed state on the symmetric subspace** $\vee^n\mathbb C^d$: a density matrix $\psi$ with $\Pi_{\mathrm{sym}}\psi=\psi$.
--   4. **The moment operators** (Definition 5.2, p. 31) $M^{(k)}_{\mathrm{mom}}=d[n]\int|u\rangle\langle u|^{\otimes n}\otimes\hat\sigma_u^{\otimes k}\,du$ and $\mathrm{Lower}_{\mathrm{mom}}=\frac{d+n}{n^2}\,d[n]\int|u\rangle\langle u|^{\otimes(n+2)}du$ (Lemma 5.6).
--   5. **Approximate unitary designs** (Definition 4.1, p. 24): $P$ is an $\varepsilon$-approximate unitary $t$-design if it is a probability distribution on $U(d)$ and $(1-\varepsilon)H_t(\eta)\preceq C_t(\eta)\preceq(1+\varepsilon)H_t(\eta)$ for every PSD $\eta$, with $C_t(\eta)=\mathbf E_{V\sim P}[V^{\otimes t}\eta V^{\dagger\otimes t}]$ and $H_t$ the same twirl over Haar measure.
--   6. **The [GKKT20] measurement with a design** (Figure 9, p. 25): for each copy draw $V_i\sim P$ independently, rotate by $V_i$ and measure in the computational basis with outcome $j_i$; set $\hat\rho_i=(d+1)V_i^\dagger|j_i\rangle\langle j_i|V_i-I_d$ and $\hat\rho_{\mathrm{avg}}=\frac1n\sum_i\hat\rho_i$. The joint law of the outcomes on any $n$-register state $\Sigma$ is that of the POVM $\bigotimes_iV_i^\dagger|j_i\rangle\langle j_i|V_i$ with $V_i\sim P$ i.i.d.; on $|v\rangle\langle v|^{\otimes n}$ the copies are i.i.d.
--   7. A **top eigenvector** of a Hermitian matrix $A$: a unit eigenvector whose eigenvalue is the largest, and the operator norm $\|X\|_\infty$ (the published `MixedCloning.Optimal.operatorNorm`).
--
--   **Formalization Note** The outcome of Hayashi's measurement is represented by its density with respect to $du$; expectations of operator-valued functions are entrywise integrals. Inner products are $\langle v|w\rangle=\sum_i\overline{v_i}w_i$.
-- source:
--   Pelecanos, Spilecki, Tang, Wright, Mixed state tomography reduces to pure state tomography, arXiv:2511.15806v1, p. 6 (Eq. (1)), p. 7 (Figure 3), p. 24 (Definition 4.1), p. 25 (Figure 9), p. 31 (Definition 5.2), p. 32 (Lemma 5.6, Lower_mom)

import Mathlib
import Definitions.hex_a6.hex_cd.Def_MixedTomoReduction_Tensor
import Definitions.hex_44.hex_fc.Def_MixedCloning_Optimal_Schur

/-!
# Hayashi's measurement, the Grier–Pashayan–Schaeffer estimator, moment operators,
# approximate unitary designs and the [GKKT20] measurement

Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1: Eq. (1) (p. 6), Figure 3 (p. 7),
Definition 4.1 (p. 24), Figure 9 (p. 25), Definition 5.2 (p. 31), Lemma 5.6 (p. 32).
-/

noncomputable section

namespace MixedTomoReduction

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

variable {a : Type} [Fintype a] [DecidableEq a]

/-! ### Vectors -/

/-- `|v⟩` is a unit vector: `Σᵢ |vᵢ|² = 1`. -/
def IsUnitVec (v : a → ℂ) : Prop := ∑ i, ‖v i‖ ^ 2 = 1

/-- The inner product `⟨v|w⟩ = Σᵢ conj(vᵢ) wᵢ`. -/
def braket (v w : a → ℂ) : ℂ := star v ⬝ᵥ w

/-- `|v̂⟩` is a top (unit) eigenvector of the Hermitian matrix `A`: a unit eigenvector whose
eigenvalue `μ` is the largest eigenvalue, i.e. `⟨w|A|w⟩ ≤ μ ⟨w|w⟩` for every `w`
(Figure 9, step 4, p. 25). -/
def IsTopEigenvector (A : Op a) (v : a → ℂ) : Prop :=
  IsUnitVec v ∧ ∃ μ : ℝ, A *ᵥ v = (μ : ℂ) • v ∧
    ∀ w : a → ℂ, (braket w (A *ᵥ w)).re ≤ μ * ∑ i, ‖w i‖ ^ 2

/-- The operator norm `‖X‖_∞` (p. 14), the norm of `X` as a map of `ℓ²(a)`; this is the published
`MixedCloning.Optimal.operatorNorm`. -/
abbrev opNorm (X : Op a) : ℝ := operatorNorm X

/-! ### Hayashi's measurement and the Grier–Pashayan–Schaeffer estimator -/

/-- The Born weight `d[n] · tr(|u⟩⟨u|^{⊗n} · ψ)` of the outcome `u` of Hayashi's POVM
`{d[n] |u⟩⟨u|^{⊗n} du}` (Eq. (1), p. 6; Eq. (21), p. 29), with `d = |a|`. -/
def hayashiWeight (n : ℕ) (ψ : Op (Word a n)) (u : a → ℂ) : ℝ :=
  (symDim a n : ℝ) * ((tensorPower n (pure u) * ψ).trace).re

/-- The outcome law of Hayashi's measurement on the `n`-register state `ψ`: density
`d[n] tr(|u⟩⟨u|^{⊗n} ψ)` with respect to `du` (a probability measure when `ψ` is a state on the
symmetric subspace). -/
def hayashiLaw (n : ℕ) (ψ : Op (Word a n)) : Measure (a → ℂ) :=
  (uniformPure a).withDensity fun u => ENNReal.ofReal (hayashiWeight n ψ u)

/-- `E_{|v⟩}[F(v)] = ∫ d[n] tr(|u⟩⟨u|^{⊗n} ψ) F(u) du` for the outcome `|v⟩` of Hayashi's
measurement on `ψ` and an operator-valued `F` (proof of Proposition 5.3, p. 31). -/
def hayashiMean {b : Type} (n : ℕ) (ψ : Op (Word a n)) (F : (a → ℂ) → Op b) : Op b :=
  opIntegral (uniformPure a) fun u => (hayashiWeight n ψ u : ℂ) • F u

/-- The Grier–Pashayan–Schaeffer estimator `σ̂_v = ((d+n)/n) |v⟩⟨v| − (1/n) I_d` (Figure 3,
p. 7), with `d = |a|`. -/
def gpsEst (n : ℕ) (v : a → ℂ) : Op a :=
  (((Fintype.card a : ℂ) + n) / n) • pure v - ((n : ℂ)⁻¹) • (1 : Op a)

/-- `ψ` is a mixed state on the symmetric subspace `∨ⁿℂᵈ`: a density matrix with
`Π_sym ψ = ψ` (p. 31). -/
def IsSymState (n : ℕ) (ψ : Op (Word a n)) : Prop :=
  QAlgorithms.IsDensityMatrix ψ ∧ symProjector a n * ψ = ψ

/-- The `k`-th moment operator `M^{(k)}_mom = d[n] ∫ |u⟩⟨u|^{⊗n} ⊗ σ̂_u^{⊗k} du` on `n + k`
registers (Definition 5.2, p. 31). -/
def momentOp (n k : ℕ) : Op (Word a (n + k)) :=
  (symDim a n : ℂ) • opIntegral (uniformPure a) fun u =>
    tensorAppend (tensorPower n (pure u)) (tensorPower k (gpsEst n u))

/-- `Lower_mom = ((d+n)/n²) · d[n] · ∫ |u⟩⟨u|^{⊗(n+2)} du` (Lemma 5.6, p. 32). -/
def lowerMom (n : ℕ) : Op (Word a (n + 2)) :=
  ((((Fintype.card a : ℂ) + n) / (n : ℂ) ^ 2) * (symDim a n : ℂ)) •
    opIntegral (uniformPure a) fun u => tensorPower (n + 2) (pure u)

/-! ### Approximate unitary designs (Definition 4.1, p. 24) -/

/-- The `t`-fold twirl `η ↦ E_{V∼μ}[V^{⊗t} η V^{†,⊗t}]` (`C_t` for `μ = P`, `H_t` for Haar). -/
def twirl (μ : Measure (Matrix.unitaryGroup a ℂ)) (t : ℕ) (η : Op (Word a t)) : Op (Word a t) :=
  opIntegral μ fun V => tensorPower t (V : Op a) * η * (tensorPower t (V : Op a))ᴴ

/-- `P` is an `ε`-approximate unitary `t`-design: a probability distribution on `U(a)` with
`(1−ε) H_t(η) ⪯ C_t(η) ⪯ (1+ε) H_t(η)` for every PSD `η` on `(ℂ^a)^{⊗t}` (Definition 4.1). -/
def IsApproxDesign (ε : ℝ) (t : ℕ) (P : Measure (Matrix.unitaryGroup a ℂ)) : Prop :=
  IsProbabilityMeasure P ∧ ∀ η : Op (Word a t), η.PosSemidef →
    (twirl P t η - (((1 - ε : ℝ)) : ℂ) • twirl (haarU a) t η).PosSemidef ∧
    ((((1 + ε : ℝ)) : ℂ) • twirl (haarU a) t η - twirl P t η).PosSemidef

/-! ### The [GKKT20] measurement with a design (Figure 9, p. 25) -/

/-- One single-copy outcome: the sampled unitary `V` and the computational-basis outcome `j`. -/
abbrev GkktOutcome (a : Type) [Fintype a] [DecidableEq a] := Matrix.unitaryGroup a ℂ × a

/-- The effect `V†|j⟩⟨j|V` of the outcome `(V, j)`. -/
def basisRot (ω : GkktOutcome a) : Op a :=
  pure ((ω.1 : Matrix a a ℂ)ᴴ *ᵥ Pi.single ω.2 1)

/-- The single-copy estimate `ρ̂ = (d+1) V†|j⟩⟨j|V − I_d` (Figure 9, step 2(c)). -/
def gkktSnapshot (ω : GkktOutcome a) : Op a :=
  ((Fintype.card a : ℂ) + 1) • basisRot ω - (1 : Op a)

/-- `ρ̂_avg = (1/n)(ρ̂₁ + ⋯ + ρ̂ₙ)` (Figure 9, step 3). -/
def gkktAvg {n : ℕ} (ω : Fin n → GkktOutcome a) : Op a :=
  ((n : ℂ)⁻¹) • ∑ i, gkktSnapshot (ω i)

variable [MeasurableSpace a] [MeasurableSingletonClass a]

/-- Law of one outcome `(V, j)`: `V ∼ P`, then `j` with probability `⟨j|V σ V†|j⟩` (Figure 9,
steps 2(a)–(b)) on the single-copy state `σ`. -/
def gkktLaw1 (P : Measure (Matrix.unitaryGroup a ℂ)) (σ : Op a) : Measure (GkktOutcome a) :=
  (P.prod Measure.count).withDensity fun ω => ENNReal.ofReal ((basisRot ω * σ).trace.re)

/-- Law of the outcomes `((V₁, j₁), …, (Vₙ, jₙ))` of Figure 9 run on an `n`-register state `Σ`:
the `Vᵢ` are drawn independently from `P`, the `i`-th register is rotated by `Vᵢ` and measured in
the computational basis, so the POVM element is `⊗ᵢ Vᵢ†|jᵢ⟩⟨jᵢ|Vᵢ` (independent measurements
across the copies). On `|v⟩⟨v|^{⊗n}` it is the `n`-fold product of `gkktLaw1 P |v⟩⟨v|`. -/
def gkktLaw (P : Measure (Matrix.unitaryGroup a ℂ)) (n : ℕ) (σ : Op (Word a n)) :
    Measure (Fin n → GkktOutcome a) :=
  (Measure.pi fun _ : Fin n => P.prod Measure.count).withDensity fun ω =>
    ENNReal.ofReal ((prodOp (fun i => basisRot (ω i)) * σ).trace.re)

end MixedTomoReduction


