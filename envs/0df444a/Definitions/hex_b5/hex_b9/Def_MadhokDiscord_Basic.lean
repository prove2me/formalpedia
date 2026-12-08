-- Prove2me | Definitions.hex_b5.hex_b9.Def_MadhokDiscord_Basic
-- name    : MadhokDiscord_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:02.656799+00:00
-- url     : https://prove2.me/theorems/b5b9b1b0-5775-5353-8c3c-283f77a93ecf
-- title:
--   Eqs. (1)-(4): $S(A|B)$, post-measurement state $\rho'$, $\mathcal J$ and $\mathcal D$ over all POVMs, minimal mark-up, tensor powers, $\overline{\mathcal J},\overline{\mathcal D}$
-- statement:
--   Let $\rho_{AB}$ be a state on $\mathcal H_A\otimes\mathcal H_B$ (finite dimensional; indexed by $A\times B$, $A$ first). $S$ is the von Neumann entropy in bits, $\rho_A=\mathrm{Tr}_B\rho$, $\rho_B=\mathrm{Tr}_A\rho$, $I(A:B)=S(A)+S(B)-S(A,B)$.
--
--   * **Conditional entropy** (the cost of state merging, p. 2): $S(A|B)=S(A,B)-S(B)$.
--   * **Post-measurement state** (p. 3): for a POVM $\{\Pi_j\}_{j<n}$ on $B$, $\rho'_{AB'}=\sum_j p_j\rho_{A|j}\otimes|j\rangle\langle j|$ on $\mathcal H_A\otimes\mathbb C^n$, where $p_j\rho_{A|j}=\mathrm{Tr}_B((I_A\otimes\Pi_j)\rho_{AB})$; the register states $|j\rangle\langle j|$ are the paper's orthogonal Neumark projectors $\pi_j$.
--   * **Classical correlation** (Eq. (1)): $\mathcal J(\rho_{AB})=\max_{\{\Pi_i\}}\big(S(\rho_A)-\tilde S_{\{\Pi_i\}}(A|B)\big)$ over **all** POVMs on $B$ with finitely many outcomes, $\tilde S_{\{\Pi_i\}}(A|B)=\sum_ip_iS(\rho_{A|i})$.
--   * **Quantum discord** (Eq. (2)): $\mathcal D(\rho_{AB})=I(\rho_{AB})-\mathcal J(\rho_{AB})$, measured on $B$.
--   * **Minimal mark-up** (p. 3): $\min_{\{\Pi\}}\big[S(A'|B')_{\rho'}-S(A|B)_\rho\big]$ over all POVMs on $B$.
--   * **Tensor powers**: $\rho^{\otimes n}$ as a state of $A^n|B^n$ (Alice holds all $A$ factors, Bob all $B$ factors; measurements of $B^n$ are collective), and $\rho\otimes\sigma$ of $A_1A_2|B_1B_2$.
--   * **Regularized quantities** (Eqs. (3)-(4)): $\overline{\mathcal J}(\rho)=\lim_n\mathcal J(\rho^{\otimes n})/n$, $\overline{\mathcal D}(\rho)=\lim_n\mathcal D(\rho^{\otimes n})/n$.
--   * **Shannon entropy** $H(p)=-\sum_jp_j\log_2p_j$.
--
--   **Formalization Note** The maximum in $\mathcal J$ and the minimum in the mark-up are `sSup`/`sInf` of the sets of values (nonempty and bounded for density matrices); attainment is stated where a theorem needs it. POVMs are `QAlgorithms.IsPOVM` families `Fin n → Matrix B B ℂ` for every `n`, not restricted to rank one, which is why the published `DattaDiscord.classicalCorr`/`discord` (rank-one POVMs only) are not reused. Eq. (2) prints a second line $S(\rho_A)-S(\rho_{AB})+\min\tilde S$; expanding the first line $I-\mathcal J$ gives $S(\rho_B)-S(\rho_{AB})+\min\tilde S$, so the definition follows the first line (the second line's $S(\rho_A)$ is a typo for $S(\rho_B)$; the paper's own p. 3 identity $\mathcal D=S(A'|B')-S(A|B)$ also gives $S(\rho_B)$). The regularized quantities are `limUnder`; the statements using them also assert that the limits exist.
-- source:
--   Madhok, Datta, Interpreting quantum discord through quantum state merging, arXiv:1008.4135v2, Eqs. (1)-(4), pp. 1-2; p. 2 (S(A|B)); p. 3 (ρ′)

import Definitions.hex_8e.hex_0c.Def_DattaDiscord_mutualInfo
import Definitions.hex_39.hex_64.Def_DattaDiscord_measuredCondEntropy

open scoped ComplexConjugate
open Filter Topology

namespace MadhokDiscord

/-!
# Conditional entropy, post-measurement state, classical correlation, discord, regularization

V. Madhok, A. Datta, *Interpreting quantum discord through quantum state merging*,
arXiv:1008.4135v2: Eqs. (1)-(2), p. 1; Eqs. (3)-(4), pp. 1-2; S(A|B) = S(A,B) − S(B), p. 2;
the post-measurement state ρ′_AB = Σ_j p_j ρ_{A|j} ⊗ π_j, p. 3.

A bipartite state of `A ⊗ B` is a matrix indexed by `A × B` (`A` first). The measured party is
always `B`. Entropies are the published `QAlgorithms.vnEntropy` (bits); `ρ_A` is
`QAlgorithms.traceRight ρ` (trace out `B`) and `ρ_B` is `QAlgorithms.traceLeft ρ` (trace out `A`).
-/

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- **Conditional entropy** (the cost of state merging), p. 2: `S(A|B) = S(A,B) − S(B)` for any
bipartite matrix `σ` on `A × B`. -/
noncomputable def condEntropy (σ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  QAlgorithms.vnEntropy σ - QAlgorithms.vnEntropy (QAlgorithms.traceLeft σ)

/-- **Post-measurement state** of p. 3, `ρ′_{AB′} = Σ_j p_j ρ_{A|j} ⊗ π_j`, for a POVM
`M = (M_0, …, M_{n-1})` on `B`, with the outcome recorded in a register `B′ = Fin n`
(`π_j = |j⟩⟨j|`, mutually orthogonal rank-one projectors of a Neumark extension).

**Formalization Note** `p_j ρ_{A|j} = Tr_B((I_A ⊗ M_j) ρ_AB)` is written without the division by
`p_j` (so an outcome of probability zero contributes the zero matrix). -/
noncomputable def postMeas {n : ℕ} (ρ : Matrix (A × B) (A × B) ℂ) (M : Fin n → Matrix B B ℂ) :
    Matrix (A × Fin n) (A × Fin n) ℂ :=
  ∑ j, Matrix.kronecker
    (QAlgorithms.traceRight (Matrix.kronecker (1 : Matrix A A ℂ) (M j) * ρ))
    (Matrix.single j j (1 : ℂ))

/-- **Classical correlation** `J(ρ_AB) = max_{Π} (S(ρ_A) − S̃_Π(A|B))`, Eq. (1), p. 1, the
optimum over **all** POVMs `Π` on `B` with any finite number of outcomes
(`S̃_Π(A|B) = Σ_i p_i S(ρ_{A|i})` is the published `DattaDiscord.measuredCondEntropy`).

**Formalization Note** The maximum is the supremum `sSup` of the set of values. For a density
matrix the set is nonempty (the one-outcome POVM `{I}`) and bounded above by `S(ρ_A)`
(`S̃ ≥ 0`), so `sSup` is the least upper bound; that the supremum is attained is not part of the
definition. Unlike the published `DattaDiscord.classicalCorr`, POVMs are not restricted to rank
one: Eq. (1) optimizes over all `{Π_i}`. -/
noncomputable def classicalCorr (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  sSup {x : ℝ | ∃ (n : ℕ) (M : Fin n → Matrix B B ℂ), QAlgorithms.IsPOVM M ∧
    x = QAlgorithms.vnEntropy (QAlgorithms.traceRight ρ) - DattaDiscord.measuredCondEntropy ρ M}

/-- **Quantum discord** `D(ρ_AB) = I(ρ_AB) − J(ρ_AB)`, Eq. (2), first line, p. 1, measured on `B`
(`I` is the published `DattaDiscord.mutualInfo`, `S(A) + S(B) − S(A,B)`).

**Formalization Note** The second line of Eq. (2) prints `S(ρ_A) − S(ρ_AB) + min S̃`; expanding
`I − J` gives `S(ρ_B) − S(ρ_AB) + min S̃`, so the definition follows the first line. -/
noncomputable def discord (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  DattaDiscord.mutualInfo ρ - classicalCorr ρ

/-- **Minimal mark-up** in the cost of state merging, p. 3: the least increase
`S(A′|B′)_{ρ′} − S(A|B)_ρ` of the conditional entropy over all POVMs on `B` (any finite number of
outcomes), `ρ′ = postMeas ρ M`.

**Formalization Note** The minimum is the infimum `sInf` of the set of values; for a density
matrix the set is nonempty and bounded below by `0` (mark-up inequality, p. 3). -/
noncomputable def minMarkup (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  sInf {x : ℝ | ∃ (n : ℕ) (M : Fin n → Matrix B B ℂ), QAlgorithms.IsPOVM M ∧
    x = condEntropy (postMeas ρ M) - condEntropy ρ}

/-- **Tensor power** `ρ_AB^{⊗n}`, Eqs. (3)-(4), as a bipartite state of `A^n | B^n`: the matrix on
`(Fin n → A) × (Fin n → B)` with entries `∏_k ρ((a_k, b_k), (a'_k, b'_k))`. Alice holds all the
`A` factors and Bob all the `B` factors; a POVM on `Fin n → B` is a collective measurement of
`B^n`. At `n = 0` it is the `1 × 1` matrix `1`. -/
def tensorPow (ρ : Matrix (A × B) (A × B) ℂ) (n : ℕ) :
    Matrix ((Fin n → A) × (Fin n → B)) ((Fin n → A) × (Fin n → B)) ℂ :=
  Matrix.of fun x y => ∏ k, ρ (x.1 k, x.2 k) (y.1 k, y.2 k)

/-- **Tensor product of two bipartite states** `ρ_{A₁B₁} ⊗ σ_{A₂B₂}`, regrouped as the bipartite
state of `A₁A₂ | B₁B₂` (measured on `B₁B₂`): entries
`ρ((a₁,b₁),(a₁',b₁')) σ((a₂,b₂),(a₂',b₂'))`. -/
def tensor2 {A₁ B₁ A₂ B₂ : Type*} (ρ : Matrix (A₁ × B₁) (A₁ × B₁) ℂ)
    (σ : Matrix (A₂ × B₂) (A₂ × B₂) ℂ) :
    Matrix ((A₁ × A₂) × (B₁ × B₂)) ((A₁ × A₂) × (B₁ × B₂)) ℂ :=
  Matrix.of fun x y => ρ (x.1.1, x.2.1) (y.1.1, y.2.1) * σ (x.1.2, x.2.2) (y.1.2, y.2.2)

/-- **Regularized classical correlation** `J̄(ρ_AB) = lim_{n→∞} J(ρ_AB^{⊗n})/n`, Eq. (4), p. 2.

**Formalization Note** `limUnder`: the value is the limit when it exists (the milestone Eq. (3)
asserts that it does); statements about it also assert convergence. -/
noncomputable def classicalCorrReg (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  limUnder atTop (fun n : ℕ => classicalCorr (tensorPow ρ n) / n)

/-- **Regularized discord** `D̄(ρ_AB) = lim_{n→∞} D(ρ_AB^{⊗n})/n`, Eq. (3), pp. 1-2.

**Formalization Note** `limUnder`, as for `classicalCorrReg`. -/
noncomputable def discordReg (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  limUnder atTop (fun n : ℕ => discord (tensorPow ρ n) / n)

/-- **Shannon entropy** in bits `H(p) = −Σ_j p_j log₂ p_j` of a finite distribution (Eq. (9), p. 3;
`0 log 0 = 0` since `Real.logb 2 0 = 0`). -/
noncomputable def shannon2 {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  ∑ j, -(p j * Real.logb 2 (p j))

/-! ### Sanity tests -/

example (ρ : Matrix (A × B) (A × B) ℂ) (x y : (Fin 0 → A) × (Fin 0 → B)) :
    tensorPow ρ 0 x y = 1 := by
  simp [tensorPow]

example (ρ : Matrix (A × B) (A × B) ℂ) (a a' : A) (b b' : B) :
    tensorPow ρ 1 (fun _ => a, fun _ => b) (fun _ => a', fun _ => b') = ρ (a, b) (a', b') := by
  simp [tensorPow]

example (ρ : Matrix (A × B) (A × B) ℂ) (M : Fin 0 → Matrix B B ℂ) : postMeas ρ M = 0 := by
  simp [postMeas]

end MadhokDiscord


