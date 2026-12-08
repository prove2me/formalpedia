-- Prove2me | Definitions.hex_24.hex_ec.Def_ChoiAlmostIID_Capacity
-- name    : ChoiAlmostIID_Capacity
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:17.527372+00:00
-- url     : https://prove2.me/theorems/24ecc032-d01c-57c4-a560-3ff362fbc339
-- title:
--   Classical and quantum codes, capacities $C(\mathbf N)$, $Q(\mathbf N)$, the class $\mathfrak S_\Phi$, universal capacities $C_{\mathrm{univ}}$, $Q_{\mathrm{univ}}$ (Definitions 3-6)
-- statement:
--   * An $(n,M_n)$ classical code: a finite nonempty message set, encoding states $\rho_m\in\mathcal D(A^n)$, a decoding POVM $\{D_m\}$ on $B^n$; $\varepsilon_{\max}=\max_m(1-\mathrm{Tr}[D_m\mathcal N(\rho_m)])$ (69).
--   * $R\ge0$ achievable for $\mathbf N$: codes with $\varepsilon_{\max}\to0$ and $\liminf\frac1n\log_2M_n\ge R$; $C(\mathbf N)$ the supremum (70)-(71); $C(\Phi)=C(\{\Phi^{\otimes n}\})$.
--   * $\mathfrak S_\Phi$: channel sequences with one $r_n\in\{0,\dots,n\}$, $r_n/n\to0$, such that every $\mathcal N^{(n)}$ ($n\ge1$) is $(n\ r_n)$-Choi-almost-iid along $\Phi$.
--   * Universally achievable (Definition 4): one code sequence with the rate condition and $\varepsilon_{\max}\to0$ for every $\mathbf N\in\mathfrak S_\Phi$; $C_{\mathrm{univ}}(\mathfrak S_\Phi)$ the supremum (76).
--   * Quantum code: a nonempty finite-dimensional message system $M_n$, encoding $\mathcal E\in\mathrm{CPTP}(M_n,A^n)$, decoding $\mathcal D\in\mathrm{CPTP}(B^n,M_n)$; $\varepsilon_\diamond=\frac12\|\mathcal D\circ\mathcal N\circ\mathcal E-\mathrm{id}\|_\diamond$ (135); $Q(\mathbf N)$, $Q(\Phi)$, $Q_{\mathrm{univ}}(\mathfrak S_\Phi)$ as in the classical case (136)-(142).
--
--   **Formalization Note** Logarithms are base 2. $\liminf\frac1n\log_2M_n\ge R$ is encoded as $\forall\delta>0$, eventually $\frac1n\log_2M_n\ge R-\delta$ (the same condition, liminf taken in the extended reals). Capacities are suprema in $[0,\infty]$ of `ENNReal.ofReal R` over achievable $R\ge0$, since the paper does not prove achievable rates bounded.
-- source:
--   arXiv:2610.00442v1, Definition 3, pp. 15-16; class S_Phi, p. 16; Definition 4, p. 16; Definition 5, pp. 24-25; Definition 6, p. 25

import Mathlib
import Definitions.hex_49.hex_c3.Def_ChoiAlmostIID_AlmostIID

open Matrix Filter Topology
open scoped ComplexOrder ENNReal

namespace ChoiAlmostIID

/-!
# Codes, capacities, the class `𝔖_Φ` and the universal capacities

Ye, Bergh, Datta, arXiv:2610.00442v1, Definition 3 (pp. 15-16), the class `𝔖_Φ` (p. 16),
Definition 4 (p. 16), Definition 5 (pp. 24-25), Definition 6 (p. 25).

Conventions.
* Logarithms are base two (Sections 4 and 5).
* `lim inf_n (1/n) log M_n ≥ R` is encoded as `∀ δ > 0, ∀ᶠ n, (1/n) log₂ M_n ≥ R − δ`, which is
  the same condition for every real sequence (the liminf taken in the extended reals) and avoids
  the junk value of `Filter.liminf` on an unbounded real sequence.
* Capacities are suprema of achievable rates `R ≥ 0` taken in `ℝ≥0∞` (`⨆ R, ENNReal.ofReal R`):
  the paper does not prove the set of achievable rates bounded, and a real `sSup` of an
  unbounded set is `0`.
* A channel sequence `N = {𝒩^{(n)}}_{n ∈ ℕ}` is a family of channels `𝒩^{(n)} ∈ CPTP(A^n, B^n)`.
-/

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- A sequence of maps `𝒩^{(n)} : ℒ(A^n) → ℒ(B^n)`, `n ∈ ℕ`. -/
abbrev ChannelSeq (a b : Type) := (n : ℕ) → SupOp (Fin n → a) (Fin n → b)

/-- A channel sequence: every `𝒩^{(n)}` is a channel. -/
def IsChannelSeq (N : ChannelSeq a b) : Prop := ∀ n, IsCPTP (N n)

/-- The memoryless sequence `{Φ^{⊗n}}_{n ∈ ℕ}`. -/
def memoryless (Φ : SupOp a b) : ChannelSeq a b := fun n => tensorPowMap Φ n

/-- Definition 3, p. 15: an `(n, M_n)` **classical communication code**: a finite nonempty
message set `ℳ_n` (`M_n = |ℳ_n| ≥ 1`), encoding states `ρ_m ∈ 𝒟(A^n)` and a decoding POVM
`{D_m}` on `B^n` (`D_m ≥ 0`, `Σ_m D_m = 1`). -/
structure ClassicalCode (a b : Type) [Fintype a] [Fintype b] [DecidableEq b] (n : ℕ) where
  /-- The message set `ℳ_n`. -/
  Msg : Type
  [instFintype : Fintype Msg]
  [instDecEq : DecidableEq Msg]
  [instNonempty : Nonempty Msg]
  /-- Encoding states `ρ_m^{(n)}`. -/
  enc : Msg → Matrix (Fin n → a) (Fin n → a) ℂ
  enc_density : ∀ m, WildeQIT.IsDensityOperator (enc m)
  /-- Decoding POVM elements `D_m^{(n)}`. -/
  dec : Msg → Matrix (Fin n → b) (Fin n → b) ℂ
  dec_psd : ∀ m, (dec m).PosSemidef
  dec_sum : ∑ m, dec m = 1

attribute [instance] ClassicalCode.instFintype ClassicalCode.instDecEq ClassicalCode.instNonempty

/-- Eq. (69), p. 15: the **maximal error probability**
`ε_max(𝒞_n, 𝒩) = max_{m ∈ ℳ_n} (1 − Tr[D_m 𝒩(ρ_m)])` (real part; the trace is real for a
channel). -/
noncomputable def errMax {n : ℕ} (C : ClassicalCode a b n) (N : SupOp (Fin n → a) (Fin n → b)) :
    ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun m => 1 - (Matrix.trace (C.dec m * N (C.enc m))).re

/-- `lim inf_n (1/n) log₂ M_n ≥ R`, encoded as `∀ δ > 0, eventually (1/n) log₂ M_n ≥ R − δ`. -/
def RateAtLeast (M : ℕ → ℕ) (R : ℝ) : Prop :=
  ∀ δ > 0, ∀ᶠ n in atTop, R - δ ≤ Real.logb 2 (M n) / n

/-- Definition 3, Eq. (70), p. 16: `R ≥ 0` is an **achievable rate** for `N`: there are codes
`{𝒞_n}` with `ε_max(𝒞_n, 𝒩^{(n)}) → 0` and `lim inf (1/n) log M_n ≥ R`. -/
def IsAchievableC (N : ChannelSeq a b) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ C : (n : ℕ) → ClassicalCode a b n,
    Tendsto (fun n => errMax (C n) (N n)) atTop (𝓝 0) ∧
    RateAtLeast (fun n => Fintype.card (C n).Msg) R

/-- Definition 3, Eq. (71), p. 16: the **classical capacity** `C(N) = sup{R : R achievable}`
(in `ℝ≥0∞`). `C(Φ) := C({Φ^{⊗n}})`. -/
noncomputable def capC (N : ChannelSeq a b) : ℝ≥0∞ :=
  ⨆ (R : ℝ) (_ : IsAchievableC N R), ENNReal.ofReal R

/-- p. 16: the class `𝔖_Φ` of channel sequences for which there is one sequence of integers
`r_n ∈ {0, …, n}` with `r_n / n → 0` such that, for every `n ≥ 1`, `𝒩^{(n)}` is
`(n r_n)`-Choi-almost-iid along `Φ` (Definition 2 is stated for `n ≥ 1`). -/
def choiClass (Φ : SupOp a b) : Set (ChannelSeq a b) :=
  {N | IsChannelSeq N ∧ ∃ r : ℕ → ℕ, (∀ n, r n ≤ n) ∧
    Tendsto (fun n => (r n : ℝ) / n) atTop (𝓝 0) ∧
    ∀ n, 1 ≤ n → IsChoiAlmostIID n (r n) Φ (N n)}

/-- Definition 4, Eqs. (74)-(75), p. 16: `R ≥ 0` is **universally achievable** for `𝔖_Φ`: there
is ONE sequence of codes `{𝒞_n}` (independent of `N`) with `lim inf (1/n) log M_n ≥ R` such that
for every `N ∈ 𝔖_Φ`, `ε_max(𝒞_n, 𝒩^{(n)}) → 0`. -/
def IsUnivAchievableC (Φ : SupOp a b) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ C : (n : ℕ) → ClassicalCode a b n,
    RateAtLeast (fun n => Fintype.card (C n).Msg) R ∧
    ∀ N ∈ choiClass Φ, Tendsto (fun n => errMax (C n) (N n)) atTop (𝓝 0)

/-- Definition 4, Eq. (76), p. 16: the **universal classical capacity** `C_univ(𝔖_Φ)`. -/
noncomputable def capCUniv (Φ : SupOp a b) : ℝ≥0∞ :=
  ⨆ (R : ℝ) (_ : IsUnivAchievableC Φ R), ENNReal.ofReal R

/-- Definition 5, p. 24: an `(n, |M_n|)` **quantum communication code**: a finite-dimensional
message system `M_n` (`|M_n| = d_{M_n} ≥ 1`), an encoding channel `ℰ ∈ CPTP(M_n, A^n)` and a
decoding channel `𝒟 ∈ CPTP(B^n, M_n)`. -/
structure QuantumCode (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (n : ℕ) where
  /-- The message system `M_n`, `ℂ^Msg`. -/
  Msg : Type
  [instFintype : Fintype Msg]
  [instDecEq : DecidableEq Msg]
  [instNonempty : Nonempty Msg]
  /-- Encoding channel `ℰ^{(n)}`. -/
  enc : SupOp Msg (Fin n → a)
  enc_cptp : IsCPTP enc
  /-- Decoding channel `𝒟^{(n)}`. -/
  dec : SupOp (Fin n → b) Msg
  dec_cptp : IsCPTP dec

attribute [instance] QuantumCode.instFintype QuantumCode.instDecEq QuantumCode.instNonempty

/-- Eq. (135), p. 24: the **transmission error**
`ε_⋄(𝒬_n, 𝒩) = ½ ‖𝒟 ∘ 𝒩 ∘ ℰ − id_{M_n}‖_⋄`. -/
noncomputable def errDiamond {n : ℕ} (Q : QuantumCode a b n)
    (N : SupOp (Fin n → a) (Fin n → b)) : ℝ :=
  (1 / 2 : ℝ) * diamondNorm (fun X => Q.dec (N (Q.enc X)) - X)

/-- Definition 5, Eq. (136), p. 24: `R ≥ 0` is **achievable** for `N`: codes with
`ε_⋄ → 0` and `lim inf (1/n) log |M_n| ≥ R`. -/
def IsAchievableQ (N : ChannelSeq a b) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ Q : (n : ℕ) → QuantumCode a b n,
    Tendsto (fun n => errDiamond (Q n) (N n)) atTop (𝓝 0) ∧
    RateAtLeast (fun n => Fintype.card (Q n).Msg) R

/-- Definition 5, Eq. (137), p. 25: the **quantum capacity** `Q(N)` (in `ℝ≥0∞`);
`Q(Φ) := Q({Φ^{⊗n}})`. -/
noncomputable def capQ (N : ChannelSeq a b) : ℝ≥0∞ :=
  ⨆ (R : ℝ) (_ : IsAchievableQ N R), ENNReal.ofReal R

/-- Definition 6, Eqs. (140)-(141), p. 25: `R ≥ 0` is **universally achievable** for `𝔖_Φ`: ONE
code sequence (independent of `N`) with `lim inf (1/n) log |M_n| ≥ R` and `ε_⋄ → 0` for every
`N ∈ 𝔖_Φ`. -/
def IsUnivAchievableQ (Φ : SupOp a b) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ Q : (n : ℕ) → QuantumCode a b n,
    RateAtLeast (fun n => Fintype.card (Q n).Msg) R ∧
    ∀ N ∈ choiClass Φ, Tendsto (fun n => errDiamond (Q n) (N n)) atTop (𝓝 0)

/-- Definition 6, Eq. (142), p. 25: the **universal quantum capacity** `Q_univ(𝔖_Φ)`. -/
noncomputable def capQUniv (Φ : SupOp a b) : ℝ≥0∞ :=
  ⨆ (R : ℝ) (_ : IsUnivAchievableQ Φ R), ENNReal.ofReal R

end ChoiAlmostIID


