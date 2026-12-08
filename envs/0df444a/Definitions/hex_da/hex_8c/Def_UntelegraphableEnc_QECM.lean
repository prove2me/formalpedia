-- Prove2me | Definitions.hex_da.hex_8c.Def_UntelegraphableEnc_QECM
-- name    : UntelegraphableEnc_QECM
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:00:03.760722+00:00
-- url     : https://prove2.me/theorems/da8cac01-18da-5340-8529-c038150bcea2
-- title:
--   Definitions 2 and 3 — QECMs, correctness, t-to-s N-message cloning attacks over a class, cloning probability and cloning value
-- statement:
--   **Definition 2.** A QECM is $\mathcal Q=(M,K,\pi,H,\{\sigma^k_m\})$: a finite set $M$ of messages, a measurable space $K$ of keys with a probability measure $\pi$, a finite-dimensional codespace $H$ and quantum states $\sigma^k_m$ on $H$. It is **$\varepsilon$-correct** if for each $k$ there is a POVM $\{P^k_m\}_{m\in M}$ with $\int_K\operatorname{Tr}(P^k_m\sigma^k_m)\,d\pi(k)\ge1-\varepsilon$ for every $m$, and **correct** if it is $0$-correct.
--
--   **Definition 3.** A $t$-to-$s$ $N$-message cloning attack over $\mathcal F$ is $\mathcal A=(M_0,\{B_i\},\{P^{i,k}_m\},\Phi)$ with $M_0\subseteq M$ of size $N$, finite-dimensional $B_i$, POVMs $\{P^{i,k}_m\}_{m\in M_0}$ on $B_i$ for each receiver $i\in[s]$ and key $k$, and a channel $\Phi:B(H^{\otimes t})\to B(B_0\otimes\cdots\otimes B_{s-1})$ in $\mathcal F$. Its cloning probability is
--   $$c^N_{t\to s}(\mathcal Q|\mathcal A)=\int_K\frac1N\sum_{m\in M_0}\operatorname{Tr}\big[(P^{0,k}_m\otimes\cdots\otimes P^{s-1,k}_m)\,\Phi((\sigma^k_m)^{\otimes t})\big]\,d\pi(k),$$
--   and $c^N_{t\to s}(\mathcal Q|\mathcal F)=\sup_{\mathcal A}c^N_{t\to s}(\mathcal Q|\mathcal A)$ over all such attacks.
--
--   **Formalization Note** $H=\mathbb C^\iota$, $B_i=\mathbb C^{b_i}$, receivers indexed $0,\dots,s-1$ (the paper's formula indexes the POVMs $1,\dots,s$). The side conditions of Definition 2 (probability measure, states) are the predicate `IsQECM`, which also asks $k\mapsto\sigma^k_m$ to be measurable; the attack conditions are `IsCloningAttack`, which also asks the receivers' POVMs to be measurable in the key. Both measurability conditions make the integrals over keys meaningful (the paper integrates without stating them). The correctness integrand is required to be integrable. The supremum ranges over all dimension vectors $b$; the trace is real for an attack and its real part is taken.
-- source:
--   Broadbent, Culf, Rochette, Optimal Untelegraphable Encryption and Implications for Uncloneable Encryption, arXiv:2510.00903v1, Definition 2, pp. 8–9; Definition 3, p. 9

import Mathlib
import Definitions.hex_11.hex_16.Def_UntelegraphableEnc_Basic

/-!
# Quantum encryption of classical messages, cloning attacks and cloning values

Broadbent, Culf, Rochette, arXiv:2510.00903v1, Definition 2 (QECM, ε-correctness), pp. 8–9, and
Definition 3 (t-to-s N-message cloning attack over a class F, cloning probability, cloning value),
p. 9.

* `QECM` — `Q = (M, K, π, H, {σ^k_m})`: a finite message set `M`, a measurable key space `K` with a
  key distribution `π`, a finite-dimensional codespace `H = ℂ^ι`, ciphertexts `σ^k_m`.
* `IsQECM Q` — the side conditions of Definition 2: `π` is a probability measure, every `σ^k_m` is a
  state, and `k ↦ σ^k_m` is measurable.
* `IsCorrectWith ε Q`, `IsCorrect Q` — ε-correctness and correctness (= 0-correctness).
* `AttackData Q t s` — the data of a `t`-to-`s` attack: receivers' dimensions `b_i`, the message set
  `M_0`, key-dependent receivers' operators `P^{i,k}_m`, and a linear map
  `Φ : B(H^{⊗t}) → B(B_0 ⊗ ⋯ ⊗ B_{s-1})`.
* `cloningProb A` — `c^N_{t→s}(Q|A) = ∫_K (1/N) Σ_{m ∈ M_0} Tr[(P^{0,k}_m ⊗ ⋯ ⊗ P^{s-1,k}_m) Φ((σ^k_m)^{⊗t})] dπ(k)`.
* `IsCloningAttack N F A` — `A` is a `t`-to-`s` `N`-message cloning attack over `F`.
* `cloningValue Q N t s F` — `c^N_{t→s}(Q|F) = sup_A c^N_{t→s}(Q|A)` over all such attacks with
  receivers of every finite dimension.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

namespace UntelegraphableEnc

/-- A **quantum encryption of classical messages** (QECM, Definition 2, pp. 8–9):
`Q = (M, K, π, H, {σ^k_m}_{k ∈ K, m ∈ M})` with a finite set of messages `M`, a measurable space of
keys `K`, a key distribution `π`, a finite-dimensional codespace `H = ℂ^ι` and ciphertexts
`σ^k_m`. The side conditions (probability measure, states, measurability) are `IsQECM`. -/
structure QECM where
  /-- the set of messages `M` -/
  M : Type
  [fintypeM : Fintype M]
  [decEqM : DecidableEq M]
  /-- the set of keys `K` -/
  K : Type
  [measK : MeasurableSpace K]
  /-- the key distribution `π` -/
  π : Measure K
  /-- the index type of the codespace `H = ℂ^ι` -/
  ι : Type
  [fintypeι : Fintype ι]
  [decEqι : DecidableEq ι]
  /-- the ciphertexts `σ^k_m` -/
  σ : K → M → Matrix ι ι ℂ

attribute [instance] QECM.fintypeM QECM.decEqM QECM.measK QECM.fintypeι QECM.decEqι

/-- The side conditions of Definition 2: `π` is a probability measure, every ciphertext `σ^k_m` is
a quantum state, and `k ↦ σ^k_m` is measurable (entrywise), so that every integral over keys is
defined. -/
def IsQECM (Q : QECM) : Prop :=
  IsProbabilityMeasure Q.π ∧ (∀ k m, IsDensity (Q.σ k m)) ∧
    ∀ m (a c : Q.ι), Measurable fun k => Q.σ k m a c

/-- **ε-correctness** (Definition 2, p. 9): for each key `k` there is a POVM `{P^k_m}_{m ∈ M}` such
that `∫_K Tr(P^k_m σ^k_m) dπ(k) ≥ 1 − ε` for every `m ∈ M` (the integrand is required to be
integrable, so that the integral is the Lebesgue integral the paper writes). -/
def IsCorrectWith (ε : ℝ) (Q : QECM) : Prop :=
  ∃ P : Q.K → Q.M → Matrix Q.ι Q.ι ℂ, (∀ k, IsPOVM (P k)) ∧
    ∀ m, Integrable (fun k => ((P k m * Q.σ k m).trace).re) Q.π ∧
      1 - ε ≤ ∫ k, ((P k m * Q.σ k m).trace).re ∂Q.π

/-- A QECM is **correct** if it is `0`-correct (Definition 2, p. 9). -/
def IsCorrect (Q : QECM) : Prop := IsCorrectWith 0 Q

/-- The data of a `t`-to-`s` cloning attack against `Q` (Definition 3, p. 9): finite-dimensional
receivers' spaces `B_i = ℂ^{b_i}` (`i ∈ [s]`), a set of messages `M_0 ⊆ M`, operators `P^{i,k}_m` on
`B_i` for every receiver `i`, key `k` and message `m`, and a linear map
`Φ : B(H^{⊗t}) → B(B_0 ⊗ ⋯ ⊗ B_{s-1})`. The conditions are `IsCloningAttack`. -/
structure AttackData (Q : QECM) (t s : ℕ) where
  /-- the receivers' dimensions, `B_i = ℂ^{b_i}` -/
  b : Fin s → ℕ
  /-- the set `M_0` of messages -/
  M0 : Finset Q.M
  /-- the receivers' key-dependent operators `P^{i,k}_m` -/
  P : (i : Fin s) → Q.K → Q.M → Matrix (Fin (b i)) (Fin (b i)) ℂ
  /-- the cloning (or telegraphing) map `Φ : B(H^{⊗t}) → B(B_0 ⊗ ⋯ ⊗ B_{s-1})` -/
  Φ : Matrix (Fin t → Q.ι) (Fin t → Q.ι) ℂ →ₗ[ℂ] Matrix (RecvSpace b) (RecvSpace b) ℂ

/-- The **cloning probability** of an attack (Definition 3, p. 9):
`c^N_{t→s}(Q|A) = ∫_K (1/N) Σ_{m ∈ M_0} Tr[(P^{0,k}_m ⊗ ⋯ ⊗ P^{s-1,k}_m) Φ((σ^k_m)^{⊗t})] dπ(k)`
with `N = |M_0|` (the trace is real for an attack; its real part is taken). -/
noncomputable def cloningProb {Q : QECM} {t s : ℕ} (A : AttackData Q t s) : ℝ :=
  ∫ k, ((A.M0.card : ℝ)⁻¹ * ∑ m ∈ A.M0,
      ((piKron (fun i => A.P i k m) * A.Φ (tensorPow t (Q.σ k m))).trace).re) ∂Q.π

/-- `A` is a **`t`-to-`s` `N`-message cloning attack over `F`** against `Q` (Definition 3, p. 9):
`|M_0| = N`; for each receiver `i` and key `k`, `{P^{i,k}_m}_{m ∈ M_0}` is a POVM on `B_i`, measurable
in the key (so that the cloning probability is defined); `Φ` is a quantum channel; and `Φ ∈ F`. -/
def IsCloningAttack {Q : QECM} {t s : ℕ} (N : ℕ) (F : ChannelClass) (A : AttackData Q t s) :
    Prop :=
  A.M0.card = N ∧ (∀ i k, IsPOVMOn A.M0 (A.P i k)) ∧
    (∀ i, ∀ m ∈ A.M0, ∀ a c, Measurable fun k => A.P i k m a c) ∧
    IsChannel A.Φ ∧ F A.b A.Φ

/-- The **`t`-to-`s` `N`-message cloning value over `F`** (Definition 3, p. 9):
`c^N_{t→s}(Q|F) = sup_A c^N_{t→s}(Q|A)`, the supremum over all `t`-to-`s` `N`-message cloning
attacks over `F`, with receivers' spaces of every finite dimension. -/
noncomputable def cloningValue (Q : QECM) (N t s : ℕ) (F : ChannelClass) : ℝ :=
  ⨆ A : {A : AttackData Q t s // IsCloningAttack N F A}, cloningProb A.1

end UntelegraphableEnc


