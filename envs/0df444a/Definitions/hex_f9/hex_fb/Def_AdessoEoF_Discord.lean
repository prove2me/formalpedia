-- Prove2me | Definitions.hex_f9.hex_fb.Def_AdessoEoF_Discord
-- name    : AdessoEoF_Discord
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:35.095579+00:00
-- url     : https://prove2.me/theorems/f9fb239a-4cad-5e3e-9fd4-94bb058dd95f
-- title:
--   Classical correlation, quantum discord and their Gaussian versions
-- statement:
--   For a bipartite state $\rho_{AB}$:
--
--   1. A POVM on $B$ is a positive-operator-valued density $E(o)$ on a measurable outcome space with $\int E\,d\nu=I$ (continuous outcomes allowed).
--   2. Measuring $B$ gives outcome weight $p(o)=\mathrm{Tr}[\rho(I\otimes E(o))]$ and conditional state $\rho_{A|o}=\mathrm{Tr}_B[\rho(I\otimes E(o))]/p(o)$.
--   3. $J(A|B)=S(\rho_A)-\inf\int p\,S(\rho_{A|o})$ over all POVMs (Eq. (S126)), $I(A:B)=S(\rho_A)+S(\rho_B)-S(\rho_{AB})$, $D(A|B)=I(A:B)-J(A|B)$ (Eq. (S127)).
--   4. For two-mode states, $J^G$ and $D^G=I-J^G$ restrict to general-dyne measurements of $B$ with a pure Gaussian seed $\sigma_\varpi$, $E(\alpha)=\pi^{-1}D(\alpha)\sigma_\varpi D(\alpha)^\dagger$.
--
--   **Formalization Note** Correlations are differences computed in the extended reals; for Gaussian states every term is finite. Homodyne detection enters $J^G$ as a limit of general-dyne detections.
-- source:
--   G. Adesso, Optimality of Gaussian Entanglement of Formation, arXiv:2608.01909v3, Sec. S10, Eqs. (S126)-(S127), p. 19

import Mathlib
import Definitions.hex_4b.hex_7a.Def_AdessoEoF_Gaussian

open scoped ENNReal ComplexConjugate ComplexOrder
open MeasureTheory

namespace AdessoEoF

/-!
# Classical correlation, quantum discord and their Gaussian versions

G. Adesso, *Optimality of Gaussian Entanglement of Formation*, arXiv:2608.01909v3,
Sec. S10, p. 19, Eqs. (S126)–(S127); p. 20.

For a bipartite state `ρ_AB` (matrix on `ιA × ιB`):

* A POVM on `B` (`POVMOn ιB`) is given by a measurable outcome space `O`, a measure `ν` on `O`
  and a measurable positive-operator-valued density `o ↦ E(o)` with `∫ E(o) dν(o) = I`
  (entrywise); continuous outcome spaces are allowed.
* Measuring `B` gives the outcome density `p(o) = Tr[ρ_AB (I ⊗ E(o))]` and the conditional state
  `ρ_{A|o} = Tr_B[ρ_AB (I ⊗ E(o))] / p(o)`; `avgCondEnt ρ ν E = ∫ p(o) S(ρ_{A|o}) dν(o)`.
* `Jcl ρ = S(ρ_A) − inf_{POVMs on B} ∫ p S(ρ_{A|o})` (Eq. (S126), Henderson–Vedral),
  `mutualInfo ρ = S(ρ_A) + S(ρ_B) − S(ρ_AB)` and `discordQ ρ = I(A:B) − J(A|B)` (Eq. (S127)).
* For a two-mode state, Gaussian measurements on `B` are general-dyne detections with a pure
  single-mode Gaussian seed `σ_ϖ` (covariance `ϖ`): `E(α) = π⁻¹ D(α) σ_ϖ D(α)†`, `α ∈ ℂ`, with
  Lebesgue measure. `JG ρ = S(ρ_A) − inf_ϖ ∫ p S(ρ_{A|α})` and `discordG ρ = I(A:B) − J^G(A|B)`.
  The orders `B|A` are obtained from `swapState`.

**Formalization Note.** Entropies are in `ℝ≥0∞`; correlations are differences computed in
`EReal` (all terms are finite for the Gaussian states where the statements apply). Every POVM on
a separable Hilbert space has a density with respect to a finite measure, so the class of POVMs
used is the general one. Homodyne detection enters `J^G` as a limit of general-dyne detections
(Sec. S10: "including homodyne detection as a limit"); `J^G` is the supremum over pure seeds.
The seed state is selected with `Classical.choose` among Gaussian states with the given covariance
and zero first moments (a Gaussian state is determined by its moments).
-/

variable {ιA ιB : Type*}

open Classical in
/-- A POVM on `ℓ²(ιB)` with outcomes in a measurable space, given by a density with respect to
a measure. -/
structure POVMOn (ιB : Type*) : Type _ where
  /-- The outcome space. -/
  O : Type
  /-- Its σ-algebra. -/
  [mO : MeasurableSpace O]
  /-- The reference measure. -/
  ν : Measure O
  /-- The positive-operator-valued density. -/
  E : O → ιB → ιB → ℂ
  /-- `E(o) ≥ 0` (all finite principal submatrices are positive semidefinite). -/
  psd : ∀ o (s : Finset ιB), (Matrix.of fun i j : s => E o i j).PosSemidef
  /-- Measurability of the entries. -/
  meas : ∀ k k', Measurable (fun o => E o k k')
  /-- Integrability of the entries. -/
  integrable : ∀ k k', Integrable (fun o => E o k k') ν
  /-- `∫ E dν = I`. -/
  normalized : ∀ k k', ∫ o, E o k k' ∂ν = if k = k' then 1 else 0

/-- `Tr_B[ρ (I ⊗ E)]`, the unnormalized conditional state of `A`. -/
noncomputable def condState (ρ : ιA × ιB → ιA × ιB → ℂ) (E : ιB → ιB → ℂ) : ιA → ιA → ℂ :=
  fun i i' => ∑' k, ∑' k', ρ (i, k) (i', k') * E k' k

/-- The outcome weight `Tr[ρ (I ⊗ E)]`. -/
noncomputable def outcomeProb (ρ : ιA × ιB → ιA × ιB → ℂ) (E : ιB → ιB → ℂ) : ℝ :=
  (∑' i, condState ρ E i i).re

/-- The average conditional entropy `∫ p(o) S(ρ_{A|o}) dν(o)` of `A` after measuring `B`. -/
noncomputable def avgCondEnt {O : Type*} [MeasurableSpace O] (ρ : ιA × ιB → ιA × ιB → ℂ)
    (ν : Measure O) (E : O → ιB → ιB → ℂ) : ℝ≥0∞ :=
  ∫⁻ o, ENNReal.ofReal (outcomeProb ρ (E o)) *
    vnEntropy (fun i i' => condState ρ (E o) i i' / (outcomeProb ρ (E o) : ℂ)) ∂ν

/-- The classical correlation `J(A|B)` (Eq. (S126)). -/
noncomputable def Jcl (ρ : ιA × ιB → ιA × ιB → ℂ) : EReal :=
  ⨆ M : POVMOn ιB,
    ((vnEntropy (ptraceB ρ) : EReal) - (@avgCondEnt ιA ιB M.O M.mO ρ M.ν M.E : EReal))

/-- The mutual information `I(A:B) = S(ρ_A) + S(ρ_B) − S(ρ_AB)`. -/
noncomputable def mutualInfo (ρ : ιA × ιB → ιA × ιB → ℂ) : EReal :=
  (vnEntropy (ptraceB ρ) : EReal) + (vnEntropy (ptraceA ρ) : EReal) - (vnEntropy ρ : EReal)

/-- The quantum discord `D(A|B) = I(A:B) − J(A|B)` (Eq. (S127)). -/
noncomputable def discordQ (ρ : ιA × ιB → ιA × ιB → ℂ) : EReal := mutualInfo ρ - Jcl ρ

open Classical in
/-- The single-mode centered Gaussian state with covariance matrix `ϖ` (a general-dyne seed). -/
noncomputable def seedState (ϖ : Matrix (Unit × Fin 2) (Unit × Fin 2) ℝ) :
    Occ Unit → Occ Unit → ℂ :=
  if h : ∃ σ, IsGaussian1 σ 0 ϖ then h.choose else 0

/-- The general-dyne POVM density `E(α) = π⁻¹ D(α) σ_ϖ D(α)†` on a single mode. -/
noncomputable def genDyneE (ϖ : Matrix (Unit × Fin 2) (Unit × Fin 2) ℝ) (α : ℂ) :
    Occ Unit → Occ Unit → ℂ :=
  fun m n => (1 / Real.pi : ℂ) * ∑' l : Occ Unit, ∑' l' : Occ Unit,
    dispEntry α (m ()) (l ()) * seedState ϖ l l' * conj (dispEntry α (n ()) (l' ()))

/-- The Gaussian classical correlation `J^G(A|B)` of a two-mode state: the supremum over
general-dyne measurements of `B` with a pure Gaussian seed. -/
noncomputable def JG (ρ : TwoModeIdx → TwoModeIdx → ℂ) : EReal :=
  ⨆ (ϖ : Matrix (Unit × Fin 2) (Unit × Fin 2) ℝ) (_ : IsPureCM (OmegaM Unit) ϖ),
    ((vnEntropy (ptraceB ρ) : EReal) - (avgCondEnt ρ (volume : Measure ℂ) (genDyneE ϖ) : EReal))

/-- The Gaussian discord `D^G(A|B) = I(A:B) − J^G(A|B)`. -/
noncomputable def discordG (ρ : TwoModeIdx → TwoModeIdx → ℂ) : EReal := mutualInfo ρ - JG ρ

end AdessoEoF


