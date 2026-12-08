-- Prove2me | Definitions.hex_a5.hex_e4.Def_LeungSmithContinuity_Capacities
-- name    : LeungSmithContinuity_Capacities
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:39.034948+00:00
-- url     : https://prove2.me/theorems/a5e49223-a958-5179-b225-8dac7f58f93c
-- title:
--   Operational classical, quantum and private capacities $C(\mathcal N)$, $Q(\mathcal N)$, $C_p(\mathcal N)$ (Definitions 3, 5, 7)
-- statement:
--   Let $\mathcal N:A'\to B$ be a channel between finite-dimensional systems; $\log$ is base 2 and $\|\cdot\|_1=\mathrm{Tr}|\cdot|$.
--
--   1. **Definition 3.** An $(n,K,\varepsilon)$ classical code is a family of states $\rho_1,\dots,\rho_K$ on $A'^{\otimes n}$ and a decoding operation $D:B^{\otimes n}\to\{|k\rangle\langle k|\}_{k=1}^K$ (a channel into $\mathbb C^K$ whose outputs are diagonal in the basis $|k\rangle$) with $\|D(\mathcal N^{\otimes n}(\rho_k))-|k\rangle\langle k|\|_1\le\varepsilon$ for all $k$. A rate $R$ is classically achievable if for every $\varepsilon>0$ there is $n_\varepsilon$ such that for every $n\ge n_\varepsilon$ there is such a code with $K\ge1$ and $\log K\ge nR$. $C(\mathcal N)$ is the supremum of the classically achievable rates.
--   2. **Definition 5.** An $(n,K,\varepsilon)$ quantum code is a $K$-dimensional subspace $C_n\subseteq A'^{\otimes n}$ (the range of an isometry $V:\mathbb C^K\to A'^{\otimes n}$) and a decoding channel $D:B^{\otimes n}\to C_n$ with $\|D(\mathcal N^{\otimes n}(\psi))-\psi\|_1\le\varepsilon$ for every state $\psi$ on $C_n$. Achievable rates (with $\log\dim C_n\ge nR$) and $Q(\mathcal N)$ are defined as in 1.
--   3. **Definition 7.** An $(n,K,\varepsilon)$ private code is a classical code as in 1 together with a fixed state $\sigma$ on $E^{\otimes n}$ such that $\|\hat{\mathcal N}^{\otimes n}(\rho_k)-\sigma\|_1\le\varepsilon$ for all $k$, where $\hat{\mathcal N}$ is the complementary channel. Privately achievable rates and $C_p(\mathcal N)$ are defined as in 1.
--
--   **Formalization Note.** The capacities are real suprema (`sSup` on `ℝ`). The set of achievable rates is nonempty (every $R\le0$ is achieved with $K=1$) and bounded above (by $\log$ of the output dimension), so the supremum is the true one and no junk value arises. The environment of $\hat{\mathcal N}$ is the one of the Kraus-built isometric extension; another isometric extension differs by an isometry on $E$, which does not change the set of privately achievable rates. Requiring $K\ge1$ removes only the empty code, which achieves no rate that $K=1$ does not.
-- source:
--   Leung, Smith, Continuity of quantum channel capacities, arXiv:0810.4931v2, Definitions 3, 5, 7, p. 4

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_99.hex_88.Def_LeungSmithContinuity_Channels

/-!
# Operational classical, quantum and private capacities (Definitions 3, 5, 7)

Leung, Smith, *Continuity of quantum channel capacities*, arXiv:0810.4931v2, Sec. II.C, p. 4.

* **Definition 3.** "A rate `R` is ε-classically-achievable if there is an `n_ε` such that for all
  `n ≥ n_ε` there is a classical code `{ρ_k ∈ A'^n}_{k=1}^{K_n}` and a decoding operation
  `D_n : B^n → {|k⟩⟨k|}_{k=1}^{K_n}` such that `∀k, ‖D_n(N^n(ρ_k)) − |k⟩⟨k|‖₁ ≤ ε` with
  `log K_n ≥ nR`. A rate is classically-achievable if it is ε-classically achievable for all
  `ε > 0`. The classical capacity of `N`, `C(N)`, is the supremum over classically-achievable rates."
* **Definition 5.** "… a quantum code, `C_n ⊂ A'^n` and decoding operation `D_n : B^n → C_n` such
  that for all `ψ ∈ B(C_n)`, `‖D_n(N^n(ψ)) − ψ‖₁ ≤ ε` and `log dim H_{C_n} ≥ nR` …"
* **Definition 7.** Definition 3 plus `‖ρ^k_{E^n} − σ_{E^n}‖₁ ≤ ε` for all `k`, where
  `ρ^k_{E^n} = N̂^n(ρ_k)` and `σ_{E^n}` is a fixed state on `E^n`.

`‖·‖₁` is the full trace norm `Tr|·|` (Eq. (1), no factor `1/2`), the published
`WildeQIT.traceNorm`; `log` is base 2. The capacities are real suprema (`sSup` in `ℝ`); the set of
achievable rates is nonempty (every `R ≤ 0` is achievable with `K = 1`) and bounded above (by
`log` of the output dimension), so the supremum is the true one.
-/

open Matrix

namespace LeungSmithContinuity

variable {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]

/-- An `(n, K, ε)` classical code for `N` (Definition 3): `K` codeword states `ρ_k` on `A'^{⊗n}`
and a decoding operation `D : B^{⊗n} → {|k⟩⟨k|}`, i.e. a channel into the `K`-dimensional system
whose outputs are diagonal (classical) in the basis `|k⟩`, with
`‖D(N^{⊗n}(ρ_k)) − |k⟩⟨k|‖₁ ≤ ε` for every `k`. -/
def IsClassicalCode (N : WildeQIT.QChannel A' B) (n K : ℕ) (ε : ℝ) : Prop :=
  ∃ (ρ : Fin K → Matrix (Fin n → A') (Fin n → A') ℂ) (D : WildeQIT.QChannel (Fin n → B) (Fin K)),
    (∀ k, WildeQIT.IsDensityOperator (ρ k)) ∧ (∀ X, (D.apply X).IsDiag) ∧
    ∀ k, WildeQIT.traceNorm (D.apply (tensorPowApply N n (ρ k)) - Matrix.single k k 1) ≤ ε

/-- Definition 3: `R` is classically achievable for `N` if for every `ε > 0` there is `n_ε` such
that for every `n ≥ n_ε` there is a classical code with `K_n ≥ 1` codewords, `log₂ K_n ≥ nR` and
error at most `ε`. -/
def IsClassicallyAchievable (N : WildeQIT.QChannel A' B) (R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ nε : ℕ, ∀ n ≥ nε, ∃ K : ℕ, 0 < K ∧ (n : ℝ) * R ≤ Real.logb 2 K ∧
    IsClassicalCode N n K ε

/-- Definition 3: the classical capacity `C(N)`, the supremum of the classically-achievable rates. -/
noncomputable def classicalCapacity (N : WildeQIT.QChannel A' B) : ℝ :=
  sSup {R : ℝ | IsClassicallyAchievable N R}

/-- An `(n, K, ε)` quantum code for `N` (Definition 5): a `K`-dimensional code subspace
`C_n ⊆ A'^{⊗n}`, given as the range of an isometry `V : ℂ^K → A'^{⊗n}` (`V†V = I`), and a
decoding channel `D : B^{⊗n} → C_n` (with `C_n ≅ ℂ^K` via `V`), such that
`‖D(N^{⊗n}(VψV†)) − ψ‖₁ ≤ ε` for every state `ψ` on `C_n`. -/
def IsQuantumCode (N : WildeQIT.QChannel A' B) (n K : ℕ) (ε : ℝ) : Prop :=
  ∃ (V : Matrix (Fin n → A') (Fin K) ℂ) (D : WildeQIT.QChannel (Fin n → B) (Fin K)),
    Vᴴ * V = 1 ∧ ∀ ψ : Matrix (Fin K) (Fin K) ℂ, WildeQIT.IsDensityOperator ψ →
      WildeQIT.traceNorm (D.apply (tensorPowApply N n (V * ψ * Vᴴ)) - ψ) ≤ ε

/-- Definition 5: `R` is achievable for quantum communication over `N`. -/
def IsQuantumAchievable (N : WildeQIT.QChannel A' B) (R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ nε : ℕ, ∀ n ≥ nε, ∃ K : ℕ, 0 < K ∧ (n : ℝ) * R ≤ Real.logb 2 K ∧
    IsQuantumCode N n K ε

/-- Definition 5: the quantum capacity `Q(N)`, the supremum of the achievable rates. -/
noncomputable def quantumCapacity (N : WildeQIT.QChannel A' B) : ℝ :=
  sSup {R : ℝ | IsQuantumAchievable N R}

open Classical in
/-- An `(n, K, ε)` private code for `N` (Definition 7): a classical code (Definition 3) together
with a fixed state `σ` on the environment `E^{⊗n}` such that `‖N̂^{⊗n}(ρ_k) − σ‖₁ ≤ ε` for every
`k`, where `N̂` is the complementary channel of `N` (environment indexed by the Kraus index). -/
def IsPrivateCode (N : WildeQIT.QChannel A' B) (n K : ℕ) (ε : ℝ) : Prop :=
  ∃ (ρ : Fin K → Matrix (Fin n → A') (Fin n → A') ℂ) (D : WildeQIT.QChannel (Fin n → B) (Fin K))
    (σ : Matrix (Fin n → N.ι) (Fin n → N.ι) ℂ),
    (∀ k, WildeQIT.IsDensityOperator (ρ k)) ∧ (∀ X, (D.apply X).IsDiag) ∧
    (∀ k, WildeQIT.traceNorm (D.apply (tensorPowApply N n (ρ k)) - Matrix.single k k 1) ≤ ε) ∧
    WildeQIT.IsDensityOperator σ ∧
    ∀ k, WildeQIT.traceNorm (complTensorPowApply N n (ρ k) - σ) ≤ ε

/-- Definition 7: `R` is privately achievable for `N`. -/
def IsPrivatelyAchievable (N : WildeQIT.QChannel A' B) (R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ nε : ℕ, ∀ n ≥ nε, ∃ K : ℕ, 0 < K ∧ (n : ℝ) * R ≤ Real.logb 2 K ∧
    IsPrivateCode N n K ε

/-- Definition 7: the private classical capacity `C_p(N)`, the supremum of the privately-achievable
rates. -/
noncomputable def privateCapacity (N : WildeQIT.QChannel A' B) : ℝ :=
  sSup {R : ℝ | IsPrivatelyAchievable N R}

end LeungSmithContinuity


