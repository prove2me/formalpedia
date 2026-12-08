-- Prove2me | Definitions.hex_ff.hex_8d.Def_PrivCapNonAdd_LChannel
-- name    : PrivCapNonAdd_LChannel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:57.542264+00:00
-- url     : https://prove2.me/theorems/ff8d2755-091b-5d99-9036-7fb5bd4827e8
-- title:
--   Channels with a classical label output; $\chi$, $P^{(1)}$, $Q^{(1)}$, capacities $C,P,Q$ (Eqs. (2)–(6)), $Q_E$
-- statement:
--   **Labelled channels.** A channel with a classical label output from $\mathbb C^a$ to $\mathbb C^b$ is a probability space $(\Omega,\mu)$ with a family $\omega\mapsto V_\omega$ of maps $V_\omega:\mathbb C^a\to\mathbb C^b\otimes\mathbb C^E$ for one finite environment $E$. It is **valid** when every $V_\omega$ is an isometry and the family is measurable. On input $\rho$ it outputs $\int[\omega]\otimes\operatorname{Tr}_EV_\omega\rho V_\omega^\dagger\,d\mu(\omega)$. Its complement, the environment's view, holds a copy of the label: $\int[\omega]\otimes\operatorname{Tr}_BV_\omega\rho V_\omega^\dagger\,d\mu(\omega)$. This is how the paper's $\mathcal T^k_{\mathcal N}$, which outputs the classical description $[U]$ of a Haar unitary, is modelled (p. 5, Eq. (12)). An ordinary channel has a single label value (`LChannel.ofIso`). Tensor products and tensor powers use the product label and the product measure.
--
--   Every quantity conditional on the label is the $\mu$-average of the quantity at fixed $\omega$ (p. 6: "the informations conditional on $B_0$ are averages over the classical states of this register"):
--
--   * $H(B\mid B_0)=\int H(\mathcal T_\omega(\rho))\,d\mu$;
--   * Holevo information (5): $\chi_{p,\rho}(\mathcal T)=\int\big[H(\mathcal T_\omega(\sum_ip_i\rho_i))-\sum_ip_iH(\mathcal T_\omega(\rho_i))\big]d\mu$, and likewise $\chi_{p,\rho}(\tilde{\mathcal T})$;
--   * coherent information (6): $I_c(\rho,\mathcal T)=\int\big[H(\mathcal T_\omega(\rho))-H(\tilde{\mathcal T}_\omega(\rho))\big]d\mu$;
--   * $\chi(\mathcal T)=\max_{p,\rho}\chi_{p,\rho}(\mathcal T)$, $P^{(1)}(\mathcal T)=\max_{p,\rho}\big(\chi_{p,\rho}(\mathcal T)-\chi_{p,\rho}(\tilde{\mathcal T})\big)$, $Q^{(1)}(\mathcal T)=\max_\rho I_c(\rho,\mathcal T)$, over finite ensembles and density operators, taken as suprema;
--   * the capacities (2)–(4): $C=\lim_n\chi(\mathcal T^{\otimes n})/n$, $P=\lim_nP^{(1)}(\mathcal T^{\otimes n})/n$ and $Q=\lim_nQ^{(1)}(\mathcal T^{\otimes n})/n$. Each is defined as the supremum over $n\ge1$, which equals the limit by superadditivity (Fekete's lemma);
--   * the quantum mutual information $I(\rho,\mathcal N)=H(\rho)+H(\mathcal N(\rho))-H((\mathrm{id}\otimes\mathcal N)\varphi_\rho)$ and the entanglement-assisted quantum capacity by the BSST formula, $Q_E(\mathcal N)=\max_\rho\tfrac12I(\rho,\mathcal N)$ (p. 3, [21]).
--
--   **Formalization Note** Suprema are `sSup` of the sets of attained values. Each set is nonempty when the input space is nonzero and is bounded above by $\log_2$ of the output dimension, so `sSup` is the paper's maximum. The capacities are suprema over $n\ge1$ rather than limits, so no statement uses a default value. Defining the environment of a labelled channel through Stinespring isometries makes the complement, and hence $P^{(1)}$ and $I_c$, well defined; the Holevo quantities of a complement do not depend on the dilation chosen. The published Holevo-capacity definitions take an ordinary channel (`ShorAdditivityEquiv_holevoCapacity`) or a finite flag set (`RetroCorr_Separation_Holevo`). Neither covers the continuous label of $\mathcal T^k_{\mathcal N}$, so none is reused.
-- source:
--   K. Li, A. Winter, X. Zou, G.-C. Guo, The private capacity of quantum channels is not additive, arXiv:0903.4308v2, pp. 1–2, Eqs. (2)–(6); p. 3 ($Q_E$); p. 5, Eq. (12) (classical label); p. 6 (conditioning on $B_0$)

import Mathlib
import Definitions.hex_4a.hex_cc.Def_PrivCapNonAdd_Basic

/-!
# Channels with a classical label output; single-letter quantities and capacities

Li, Winter, Zou, Guo, *The private capacity of quantum channels is not additive*,
arXiv:0903.4308v2, pp. 1–2, Eqs. (2)–(6); p. 3 (`Q_E`); p. 5, Eq. (12) (classical label `[U]`);
p. 6 (quantities conditional on the classical register are averages over its values).

**Labelled channels.** The channel `𝒯^k_𝒩` of the paper outputs a classical description `[U]`
of a Haar-random unitary, a continuum of values. A *labelled channel* `T : LChannel a b` is a
probability space `(Ω, μ)` together with a family `ω ↦ V_ω` of isometries
`V_ω : ℂ^a → ℂ^b ⊗ ℂ^E` (one finite environment type `E`); on input `ρ` it outputs the
classical-quantum state `∫ [ω] ⊗ Tr_E V_ω ρ V_ω† dμ(ω)`, and its complement (the environment's
view, which also receives a copy of the classical label) is `∫ [ω] ⊗ Tr_B V_ω ρ V_ω† dμ(ω)`.
An ordinary channel `ρ ↦ Tr_E VρV†` is the case `Ω = Unit` (`LChannel.ofIso`). Tensor products use
the product measure, so `𝒯 ⊗ 𝓔` and `𝒯^{⊗n}` stay in the class.

Every entropic quantity with the label in the conditioning is the `μ`-average of the quantity of
the channel `ρ ↦ Tr_E V_ω ρ V_ω†` (p. 6); in particular, since the label is independent of the
input, the Holevo information is `χ_{p,ρ}(T) = ∫ χ_{p,ρ}(T_ω) dμ(ω)`, and likewise the
private information and the coherent information (as on p. 3, `I_c = H(B…|B0) − H(AB…|B0)`, and
Eq. (20)).

**Single-letter quantities** (Eqs. (5), (6), p. 1–2):
* Holevo information `χ_{p,ρ}(𝒩) = H(𝒩(Σ p_i ρ_i)) − Σ p_i H(𝒩(ρ_i))` (5), Holevo capacity
  `χ(𝒩) = max` over finite ensembles;
* `P^{(1)}(𝒩) = max (χ_{p,ρ}(𝒩) − χ_{p,ρ}(𝒩̃))`;
* coherent information `I_c(ρ, 𝒩) = H(𝒩(ρ)) − H(𝒩̃(ρ))` (6), `Q^{(1)}(𝒩) = max_ρ I_c(ρ, 𝒩)`.
Maxima are suprema (`sSup`) of the sets of attained values; these sets are nonempty when the
input space is nonzero and bounded above by `log₂ |B|`.

**Capacities** (Eqs. (2)–(4)): `C = lim_n χ(𝒩^{⊗n})/n`, `P = lim_n P^{(1)}(𝒩^{⊗n})/n`,
`Q = lim_n Q^{(1)}(𝒩^{⊗n})/n`. Each single-letter quantity is superadditive on tensor powers
(product ensembles), so by Fekete's lemma each limit exists and equals the supremum over `n ≥ 1`;
the capacities are defined as that supremum (bounded by `log₂ |B|`), so no statement rests on the
default value of a limit.

**Entanglement-assisted quantum capacity** (p. 3; BSST [21]):
`Q_E(𝒩) = max_ρ ½ [H(ρ) + H(𝒩(ρ)) − H((id ⊗ 𝒩) φ_ρ)]`, `φ_ρ` a purification of `ρ`
(the value does not depend on the purification; the canonical one is used).
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace PrivCapNonAdd

/-- A **channel with a classical label output** from `ℂ^a` to `ℂ^b`: a probability space
`(Ω, μ)` (the classical label, e.g. `[U]` with `U` Haar-distributed) and a family of linear maps
`iso ω : ℂ^a → ℂ^b ⊗ ℂ^E`; the channel is meaningful when every `iso ω` is an isometry and the
family is measurable (`LChannel.IsValid`). On input `ρ` it outputs `∫ [ω] ⊗ Tr_E V_ω ρ V_ω† dμ`. -/
structure LChannel (a b : Type) [Fintype a] [Fintype b] where
  /-- The label space. -/
  Ω : Type
  /-- Its σ-algebra. -/
  [mΩ : MeasurableSpace Ω]
  /-- The label distribution. -/
  μ : Measure Ω
  /-- `μ` is a probability measure. -/
  [prob : IsProbabilityMeasure μ]
  /-- The environment of the Stinespring isometries. -/
  E : Type
  [fE : Fintype E]
  [dE : DecidableEq E]
  /-- The Stinespring isometry for each label value. -/
  iso : Ω → Matrix (b × E) a ℂ

attribute [instance] LChannel.mΩ LChannel.prob LChannel.fE LChannel.dE

variable {a b a' b' : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b']

/-- A labelled channel is **valid** if every `iso ω` is an isometry and `ω ↦ iso ω` is measurable
(entrywise). -/
def LChannel.IsValid (T : LChannel a b) : Prop :=
  (∀ ω, IsIsometry (T.iso ω)) ∧ ∀ i j, Measurable fun ω => T.iso ω i j

/-- The ordinary channel `ρ ↦ Tr_E VρV†` of an isometry `V`, as a labelled channel with a trivial
label. -/
def LChannel.ofIso {e : Type} [Fintype e] [DecidableEq e] (V : Matrix (b × e) a ℂ) :
    LChannel a b where
  Ω := Unit
  μ := Measure.dirac ()
  E := e
  iso := fun _ => V

/-- Tensor product `T ⊗ S` of labelled channels (product label, product measure). -/
def LChannel.tensor (T : LChannel a b) (S : LChannel a' b') : LChannel (a × a') (b × b') where
  Ω := T.Ω × S.Ω
  μ := T.μ.prod S.μ
  E := T.E × S.E
  iso := fun ω => isoTensor (T.iso ω.1) (S.iso ω.2)

/-- Tensor power `T^{⊗n}` of a labelled channel (product label, product measure). -/
def LChannel.pow (n : ℕ) (T : LChannel a b) : LChannel (Fin n → a) (Fin n → b) where
  Ω := Fin n → T.Ω
  μ := Measure.pi fun _ => T.μ
  E := Fin n → T.E
  iso := fun ω => isoPi fun i => T.iso (ω i)

/-- The channel `ρ ↦ Tr_E V_ω ρ V_ω†` at label value `ω`. -/
def LChannel.out (T : LChannel a b) (ω : T.Ω) : Op a b := channelOf (T.iso ω)

/-- The complementary channel `ρ ↦ Tr_B V_ω ρ V_ω†` at label value `ω`. -/
def LChannel.comp (T : LChannel a b) (ω : T.Ω) : Op a T.E := complOf (T.iso ω)

/-- `H(B | B0)`: the output entropy conditional on the classical label, `∫ H(T_ω(ρ)) dμ(ω)`. -/
def LChannel.condEnt (T : LChannel a b) (ρ : Matrix a a ℂ) : ℝ :=
  ∫ ω, entropy (T.out ω ρ) ∂T.μ

/-- A finite ensemble `{p_i, ρ_i}_{i < n}` of states: probabilities and density operators. -/
def IsEnsemble {n : ℕ} (p : Fin n → ℝ) (ρ : Fin n → Matrix a a ℂ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∀ i, IsDensity (ρ i)

/-- Eq. (5): the Holevo information `χ_{p,ρ}(Φ) = H(Φ(Σ p_i ρ_i)) − Σ p_i H(Φ(ρ_i))` of a map `Φ`. -/
def holevoOp {c : Type} [Fintype c] [DecidableEq c] {n : ℕ} (Φ : Op a c) (p : Fin n → ℝ)
    (ρ : Fin n → Matrix a a ℂ) : ℝ :=
  entropy (Φ (∑ i, (p i : ℂ) • ρ i)) - ∑ i, p i * entropy (Φ (ρ i))

/-- Holevo information of a labelled channel, conditional on the label:
`χ_{p,ρ}(T) = ∫ χ_{p,ρ}(T_ω) dμ(ω)`. -/
def LChannel.holevo (T : LChannel a b) {n : ℕ} (p : Fin n → ℝ) (ρ : Fin n → Matrix a a ℂ) : ℝ :=
  ∫ ω, holevoOp (T.out ω) p ρ ∂T.μ

/-- Holevo information of the complement (the environment also holds the label):
`χ_{p,ρ}(T̃) = ∫ χ_{p,ρ}(T̃_ω) dμ(ω)`. -/
def LChannel.holevoComp (T : LChannel a b) {n : ℕ} (p : Fin n → ℝ)
    (ρ : Fin n → Matrix a a ℂ) : ℝ :=
  ∫ ω, holevoOp (T.comp ω) p ρ ∂T.μ

/-- Eq. (6): coherent information `I_c(ρ, T) = ∫ [H(T_ω(ρ)) − H(T̃_ω(ρ))] dμ(ω)`. -/
def LChannel.cohInfo (T : LChannel a b) (ρ : Matrix a a ℂ) : ℝ :=
  ∫ ω, (entropy (T.out ω ρ) - entropy (T.comp ω ρ)) ∂T.μ

/-- Holevo capacity `χ(T) = max_{p,ρ} χ_{p,ρ}(T)` over finite ensembles (p. 1), as a supremum. -/
def LChannel.chi (T : LChannel a b) : ℝ :=
  sSup {v | ∃ (n : ℕ) (p : Fin n → ℝ) (ρ : Fin n → Matrix a a ℂ),
    IsEnsemble p ρ ∧ v = T.holevo p ρ}

/-- `P^{(1)}(T) = max_{p,ρ} (χ_{p,ρ}(T) − χ_{p,ρ}(T̃))` (p. 1), as a supremum. -/
def LChannel.P1 (T : LChannel a b) : ℝ :=
  sSup {v | ∃ (n : ℕ) (p : Fin n → ℝ) (ρ : Fin n → Matrix a a ℂ),
    IsEnsemble p ρ ∧ v = T.holevo p ρ - T.holevoComp p ρ}

/-- `Q^{(1)}(T) = max_ρ I_c(ρ, T)` (p. 2), as a supremum. -/
def LChannel.Q1 (T : LChannel a b) : ℝ :=
  sSup {v | ∃ ρ : Matrix a a ℂ, IsDensity ρ ∧ v = T.cohInfo ρ}

/-- Eq. (2): classical capacity `C(T) = lim_n χ(T^{⊗n})/n = sup_{n ≥ 1} χ(T^{⊗n})/n`. -/
def LChannel.capC (T : LChannel a b) : ℝ :=
  sSup {v | ∃ n : ℕ, 1 ≤ n ∧ v = (T.pow n).chi / n}

/-- Eq. (3): private capacity `P(T) = lim_n P^{(1)}(T^{⊗n})/n = sup_{n ≥ 1} P^{(1)}(T^{⊗n})/n`. -/
def LChannel.capP (T : LChannel a b) : ℝ :=
  sSup {v | ∃ n : ℕ, 1 ≤ n ∧ v = (T.pow n).P1 / n}

/-- Eq. (4): quantum capacity `Q(T) = lim_n Q^{(1)}(T^{⊗n})/n = sup_{n ≥ 1} Q^{(1)}(T^{⊗n})/n`. -/
def LChannel.capQ (T : LChannel a b) : ℝ :=
  sSup {v | ∃ n : ℕ, 1 ≤ n ∧ v = (T.pow n).Q1 / n}

/-- Quantum mutual information between the input and the output of `𝒩`,
`I(ρ, 𝒩) = H(ρ) + H(𝒩(ρ)) − H((id ⊗ 𝒩) φ_ρ)` (p. 3). -/
def mutualInfoChannel (Φ : Op a b) (ρ : Matrix a a ℂ) : ℝ :=
  entropy ρ + entropy (Φ ρ) - entropy (idTensor a Φ (purification ρ))

/-- Entanglement-assisted quantum capacity by the BSST formula (p. 3, [21]):
`Q_E(𝒩) = max_ρ ½ [H(ρ) + H(𝒩(ρ)) − H((id ⊗ 𝒩) φ_ρ)]`, as a supremum over density operators. -/
def QE (Φ : Op a b) : ℝ :=
  sSup {v | ∃ ρ : Matrix a a ℂ, IsDensity ρ ∧ v = mutualInfoChannel Φ ρ / 2}

end PrivCapNonAdd


