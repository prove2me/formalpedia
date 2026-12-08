-- Prove2me | Definitions.hex_90.hex_ff.Def_SharpQCap_Channels
-- name    : SharpQCap_Channels
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:10:10.049127+00:00
-- url     : https://prove2.me/theorems/90ffdec0-0a91-5da2-bb81-cd4b188036df
-- title:
--   Channels $\mathcal N:A'\to B$, $(\mathrm{id}_R\otimes\mathcal N^{\otimes n})$, the complementary channel $\mathcal N^c$, degradable, antidegradable and self-complementary channels
-- statement:
--   All systems are finite-dimensional; a channel $\mathcal N:A'\to B$ is a CPTP map, given in Kraus form $\mathcal N(X)=\sum_iK_iXK_i^\dagger$ with $\sum_iK_i^\dagger K_i=I$ (the published `WildeQIT.QChannel`).
--
--   1. $(\mathrm{id}_R\otimes\mathcal N)(X)=\sum_i(I_R\otimes K_i)X(I_R\otimes K_i)^\dagger$ and $(\mathrm{id}_R\otimes\mathcal N^{\otimes n})(X)=\sum_{k}(I_R\otimes K_{k_1}\otimes\cdots\otimes K_{k_n})X(\cdots)^\dagger$ on operators of $R\otimes A'^{\otimes n}$ (the $n$ uses act in parallel).
--   2. The **complementary channel** of the Stinespring isometry $V=\sum_iK_i\otimes|i\rangle_E$ is $\mathcal N^c(X)=\mathrm{Tr}_B[VXV^\dagger]$, i.e. $\mathcal N^c(X)_{ij}=\mathrm{Tr}(K_iXK_j^\dagger)$ (Eqs. (2)–(3)).
--   3. $\mathcal N$ is **degradable** if $\mathcal N^c=\mathcal D\circ\mathcal N$ for a channel $\mathcal D:B\to E$ (Eq. (4)), and **antidegradable** if $\mathcal N=\mathcal A\circ\mathcal N^c$ for a channel $\mathcal A:E\to B$ (Eq. (5)); equalities are of maps on all operators.
--   4. $\mathcal N$ is **self-complementary** if it has a Stinespring isometry $W:A'\to D_0D_1$, $D_0\simeq D_1\simeq B$, with $\mathcal N=\mathrm{Tr}_{D_1}[W\cdot W^\dagger]$ and coinciding marginals $\mathrm{Tr}_{D_1}[WXW^\dagger]=\mathrm{Tr}_{D_0}[WXW^\dagger]$.
--
--   **Formalization Note.** Systems are finite types; $A'^{\otimes n}$ is indexed by `Fin n → A'` and $R\otimes A'$ by `R × A'`. The complement is the one of the Kraus-built isometry; as the paper notes (p. 2), another Stinespring representation changes $\mathcal N^c$ only by an isometry on $E$, which does not affect degradability or antidegradability. The module also contains the auxiliary identity $\sqrt x\cdot\sqrt x=x$ in $\mathbb C$ used to check Kraus completeness of the concrete channels.
-- source:
--   Kondra, Brinster, Kampermann, Bruß, Wyderka, Sharp Quantum Capacity Thresholds, arXiv:2608.01308v1, Sec. II and II.A, Eqs. (2)–(5), p. 2

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace

/-!
# Channels, tensor powers, complementary channels, degradability and antidegradability

Kondra, Brinster, Kampermann, Bruß, Wyderka, *Sharp Quantum Capacity Thresholds: Exponential
Strong Converses for Degradable and Antidegradable Channels*, arXiv:2608.01308v1, Sec. II and
II.A, p. 2:

* "We work with finite-dimensional systems throughout. … a channel `N : A′ → B` is a completely
  positive trace-preserving map from `L(A′)` to `L(B)`."
* "Every channel has a Stinespring representation: there is an environment `E` and an isometry
  `V : A′ → BE` with `N(ρ) = Tr_E[VρV†]` (2). The complementary channel collects what the
  environment learns, `N^c(ρ) = Tr_B[VρV†]` (3). Different Stinespring representations change
  `N^c` only by an isometry on `E`, which affects none of the definitions below."
* "`N` is degradable if there is a channel `D : B → E` with `N^c = D ∘ N` (4), and
  antidegradable if there is a channel `A : E → B` with `N = A ∘ N^c` (5)."
* "We call a channel self-complementary if it admits a Stinespring isometry `W : A′ → D0D1`, with
  `D0 ≃ D1`, whose marginals coincide under a fixed identification."

Channels are the published Kraus-form channels `WildeQIT.QChannel A' B` (finite Kraus family
`K i : Matrix B A' ℂ`, `∑ᵢ Kᵢ† Kᵢ = I`, acting by `N(X) = ∑ᵢ Kᵢ X Kᵢ†`); by the Choi–Kraus theorem
these are exactly the CPTP maps between finite-dimensional systems. Systems are finite types;
`A′^{⊗n}` is indexed by `Fin n → A′`; a bipartite system `R ⊗ A′` is indexed by `R × A′`
(reference first, Mathlib's Kronecker convention).
-/

open Matrix
open scoped Kronecker

namespace SharpQCap

open WildeQIT

section

variable {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]

/-- `(id_R ⊗ N)(X)` for an operator `X` on `R ⊗ A′`: `∑ᵢ (I_R ⊗ Kᵢ) X (I_R ⊗ Kᵢ)†`. -/
noncomputable def refApply (N : QChannel A' B) (R : Type) [Fintype R] [DecidableEq R]
    (X : Matrix (R × A') (R × A') ℂ) : Matrix (R × B) (R × B) ℂ :=
  ∑ i, ((1 : Matrix R R ℂ) ⊗ₖ N.K i) * X * ((1 : Matrix R R ℂ) ⊗ₖ N.K i)ᴴ

/-- The Kraus operators of `N^{⊗n}`: for `k : Fin n → ι`, the operator
`K_{k 0} ⊗ ⋯ ⊗ K_{k (n-1)} : A′^{⊗n} → B^{⊗n}`, with entries `∏ⱼ (K_{k j})_{y j, x j}`. -/
def powKraus (N : QChannel A' B) (n : ℕ) (k : Fin n → N.ι) :
    Matrix (Fin n → B) (Fin n → A') ℂ :=
  Matrix.of fun y x => ∏ j, N.K (k j) (y j) (x j)

/-- `(id_R ⊗ N^{⊗n})(X)` for an operator `X` on `R ⊗ A′^{⊗n}` (the `n` channel uses act in
parallel; `R` is untouched). For `n = 0` it is the identity map. -/
noncomputable def refPowApply (N : QChannel A' B) (n : ℕ) (R : Type) [Fintype R] [DecidableEq R]
    (X : Matrix (R × (Fin n → A')) (R × (Fin n → A')) ℂ) :
    Matrix (R × (Fin n → B)) (R × (Fin n → B)) ℂ :=
  ∑ k : Fin n → N.ι, ((1 : Matrix R R ℂ) ⊗ₖ powKraus N n k) * X *
    ((1 : Matrix R R ℂ) ⊗ₖ powKraus N n k)ᴴ

/-- The complementary channel `N^c(X) = Tr_B[V X V†]` of the Stinespring isometry
`V = ∑ᵢ Kᵢ ⊗ |i⟩_E` built from the Kraus operators (environment `E` with basis indexed by the
Kraus index `N.ι`): `N^c(X)_{ij} = Tr(Kᵢ X Kⱼ†)`. -/
def compl (N : QChannel A' B) (X : Matrix A' A' ℂ) : Matrix N.ι N.ι ℂ :=
  Matrix.of fun i j => (N.K i * X * (N.K j)ᴴ).trace

/-- **Degradable** (Eq. (4)): there is a channel `D : B → E` with `N^c = D ∘ N`.

The complementary channel is the one of the Kraus-built Stinespring isometry. As the paper
notes, another Stinespring representation changes `N^c` only by an isometry on `E`, which does
not affect degradability. Equality is of maps on all operators of `A′`. -/
def IsDegradable (N : QChannel A' B) : Prop :=
  ∃ D : QChannel B N.ι, ∀ X : Matrix A' A' ℂ, compl N X = D.apply (N.apply X)

/-- **Antidegradable** (Eq. (5)): there is a channel `A : E → B` with `N = A ∘ N^c`.

Same Stinespring convention as `IsDegradable`; the basis of `E` carries a classical decidable
equality (only needed to speak of channels out of `E`). -/
def IsAntidegradable (N : QChannel A' B) : Prop :=
  letI : DecidableEq N.ι := Classical.decEq _
  ∃ A : QChannel N.ι B, ∀ X : Matrix A' A' ℂ, N.apply X = A.apply (compl N X)

/-- **Self-complementary** (Sec. II.A): `N` admits a Stinespring isometry `W : A′ → D₀D₁` with
`D₀ ≃ D₁ ≃ B` (here both identified with `B`), `N(X) = Tr_{D₁}[W X W†]`, whose two marginals
coincide, `Tr_{D₁}[W X W†] = Tr_{D₀}[W X W†]` for every `X`. -/
def IsSelfComplementary (N : QChannel A' B) : Prop :=
  ∃ W : Matrix (B × B) A' ℂ, Wᴴ * W = 1 ∧ ∀ X : Matrix A' A' ℂ,
    N.apply X = partialTraceRight (W * X * Wᴴ) ∧
      partialTraceRight (W * X * Wᴴ) = partialTraceLeft (W * X * Wᴴ)

end

/-- Auxiliary identity used to check the Kraus completeness of the concrete channels of the
paper: `√x · √x = x` in `ℂ` for `x ≥ 0`. -/
lemma cSqrt_mul_self {x : ℝ} (hx : 0 ≤ x) : (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = (x : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx]

end SharpQCap


