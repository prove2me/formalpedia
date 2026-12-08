-- Prove2me | Definitions.hex_c6.hex_f9.Def_OneShotDecoupling_Merging
-- name    : OneShotDecoupling_Merging
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:29.464475+00:00
-- url     : https://prove2.me/theorems/c6f932c0-17c6-5c9d-9dbd-f2792850f85f
-- title:
--   One-way LOCC, quantum state merging and its minimal entanglement cost (Definition 5.1)
-- statement:
--   **Definition 5.1** (p. 21). Let $\rho_{AB}\in\mathcal S_=(\mathcal H_{AB})$ with purification $\rho_{ABE}=|\psi\rangle\langle\psi|$ ($\operatorname{Tr}_E\rho_{ABE}=\rho_{AB}$). A TPCPM $\mathcal E:AA_0\otimes BB_0\to A_1\otimes B_1B'B$ is a **quantum state merging of $\rho_{AB}$ with error $\varepsilon$** if it is a one-way LOCC process for $AA_0\to A_1$ vs. $BB_0\to B_1B'B$ and
--   $$(\mathcal E\otimes\mathrm{id}_E)(\Phi^K_{A_0B_0}\otimes\rho_{ABE})\approx_\varepsilon\Phi^L_{A_1B_1}\otimes\rho_{BB'E},$$
--   with $\rho_{BB'E}=(\mathcal I_{A\to B'}\otimes\mathcal I_{BE})\rho_{ABE}$, $\Phi^K,\Phi^L$ maximally entangled of Schmidt rank $K,L$, and $\approx_\varepsilon$ meaning purified distance at most $\varepsilon$. Its **entanglement cost** is $l^\varepsilon=\log K-\log L$. The **minimal entanglement cost** is the infimum of $l^\varepsilon$ over all $K,L\ge1$ and all such $\mathcal E$.
--
--   * **One-way LOCC:** $\mathcal E=\sum_x\mathcal A_x\otimes\mathcal B_x$ for finitely many outcomes $x$, with $\{\mathcal A_x\}$ CP maps $AA_0\to A_1$ whose sum is trace preserving (Alice's instrument, $x$ sent to Bob) and each $\mathcal B_x:BB_0\to B_1B'B$ a TPCPM.
--
--   **Formalization Note.** $A_0=B_0=\mathbb C^K$ and $A_1=B_1=\mathbb C^L$ carry the standard maximally entangled states, and $B'=\mathbb C^A$. This is an encoding: local isometric embeddings and compressions onto the Schmidt supports are one-way LOCC and preserve the purified distance, so they change neither the set of achievable costs nor its infimum. The infimum is taken in `EReal`: it is $-\infty$ when costs are unbounded below, e.g. for $\varepsilon\ge1$. Footnote 6 notes that the infimum need not be attained; footnote 5 notes that two-way protocols are not used.
-- source:
--   Dupuis, Berta, Wullschleger, Renner, One-Shot Decoupling, arXiv:1012.6044v3, Definition 5.1 and footnotes 5–6, p. 21

import Mathlib
import Definitions.hex_35.hex_e8.Def_OneShotDecoupling_Basic

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

namespace OneShotDecoupling

/-!
# One-shot quantum state merging and its minimal entanglement cost

Dupuis, Berta, Wullschleger, Renner, *One-Shot Decoupling*, arXiv:1012.6044v3, Definition 5.1,
p. 21 (with footnotes 5, 6), and the "minimal entanglement cost" of Theorems 5.2 and 5.3.

* **One-way LOCC** ("local operation and classical forward communication process for the
  bipartition `AA_0 → A_1` vs. `BB_0 → B_1B'B`"): Alice applies an instrument `{𝒜_x}` (CP maps
  `AA_0 → A_1` whose sum is trace preserving, finitely many outcomes `x`), sends `x`, and Bob
  applies a TPCPM `ℬ_x : BB_0 → B_1B'B`, so `ℰ = Σ_x 𝒜_x ⊗ ℬ_x`.
* **Systems** (declared encoding): `A_0 = B_0 = ℂ^K`, `A_1 = B_1 = ℂ^L`, with the standard maximally
  entangled states `Φ^K`, `Φ^L` of Schmidt rank `K`, `L`; `B' = ℂ^A` is a copy of `A`, and
  `I_{A→B'}` is the identity of the index set `A`. Operators on `AA_0 ⊗ BB_0 ⊗ E` are indexed by
  `((A × Fin K) × (B × Fin K)) × E`, and on `A_1 ⊗ B_1B'B ⊗ E` by
  `(Fin L × ((Fin L × A) × B)) × E`.
* `ρ_ABE = |ψ⟩⟨ψ|` is a purification of `ρ_AB` on a reference system `E`, and closeness `≈_ε` is
  in the purified distance (published `LeftoverQKD.purifiedDist`).
-/

variable {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E]

/-- `ψ` purifies `ρ_AB`: `Tr_E |ψ⟩⟨ψ| = ρ_AB` (so `ρ_ABE = |ψ⟩⟨ψ|` is pure). -/
def IsPurification (ψ : (A × B) × E → ℂ) (ρ : Matrix (A × B) (A × B) ℂ) : Prop :=
  QFairEx.ptraceRight (proj ψ) = ρ

/-- **One-way LOCC** map from `Ai ⊗ Bi` (Alice ⊗ Bob) to `Ao ⊗ Bo`:
`ℰ = Σ_{x} 𝒜_x ⊗ ℬ_x` with `{𝒜_x}` CP maps `Ai → Ao` summing to a TPCPM (Alice's instrument,
outcome `x` sent forward) and every `ℬ_x : Bi → Bo` a TPCPM (Bob's operation given `x`). -/
def IsOneWayLOCC {Ai Bi Ao Bo : Type} [Fintype Ai] [DecidableEq Ai] [Fintype Bi] [DecidableEq Bi]
    [Fintype Ao] [DecidableEq Ao] [Fintype Bo] [DecidableEq Bo]
    (ℰ : Matrix (Ai × Bi) (Ai × Bi) ℂ →ₗ[ℂ] Matrix (Ao × Bo) (Ao × Bo) ℂ) : Prop :=
  ∃ (n : ℕ) (𝒜 : Fin n → (Matrix Ai Ai ℂ →ₗ[ℂ] Matrix Ao Ao ℂ))
    (ℬ : Fin n → (Matrix Bi Bi ℂ →ₗ[ℂ] Matrix Bo Bo ℂ)),
    (∀ x, IsCPM (𝒜 x)) ∧ IsTPCPM (∑ x, 𝒜 x) ∧ (∀ x, IsTPCPM (ℬ x)) ∧
    ∀ Y, ℰ Y = ∑ x, QFairEx.kronMap (⇑(𝒜 x)) (⇑(ℬ x)) Y

/-- The input `Φ^K_{A_0B_0} ⊗ ρ_ABE` of (84), on `((A × A_0) × (B × B_0)) × E` with
`A_0 = B_0 = Fin K`. -/
noncomputable def mergingInput (K : ℕ) (ψ : (A × B) × E → ℂ) :
    Matrix (((A × Fin K) × (B × Fin K)) × E) (((A × Fin K) × (B × Fin K)) × E) ℂ :=
  Matrix.of fun p q =>
    maxEntProj (Fin K) (p.1.1.2, p.1.2.2) (q.1.1.2, q.1.2.2) *
      proj ψ ((p.1.1.1, p.1.2.1), p.2) ((q.1.1.1, q.1.2.1), q.2)

/-- The target `Φ^L_{A_1B_1} ⊗ ρ_{BB'E}` of (84), on `(A_1 × ((B_1 × B') × B)) × E` with
`A_1 = B_1 = Fin L`, `B' = A` and `ρ_{BB'E} = (I_{A→B'} ⊗ I_{BE}) ρ_ABE`. -/
noncomputable def mergingTarget (L : ℕ) (ψ : (A × B) × E → ℂ) :
    Matrix ((Fin L × ((Fin L × A) × B)) × E) ((Fin L × ((Fin L × A) × B)) × E) ℂ :=
  Matrix.of fun p q =>
    maxEntProj (Fin L) (p.1.1, p.1.2.1.1) (q.1.1, q.1.2.1.1) *
      proj ψ ((p.1.2.1.2, p.1.2.2), p.2) ((q.1.2.1.2, q.1.2.2), q.2)

/-- **Definition 5.1** (p. 21): a TPCPM `ℰ : AA_0 ⊗ BB_0 → A_1 ⊗ B_1B'B` is a **quantum state
merging of `ρ_AB` with error `ε`** (for the purification `ρ_ABE = |ψ⟩⟨ψ|` and entanglement
`Φ^K`, `Φ^L`) if it is one-way LOCC for `AA_0 → A_1` vs. `BB_0 → B_1B'B` and
`(ℰ ⊗ id_E)(Φ^K_{A_0B_0} ⊗ ρ_ABE) ≈_ε Φ^L_{A_1B_1} ⊗ ρ_{BB'E}` (84). -/
def IsStateMerging (ψ : (A × B) × E → ℂ) (ε : ℝ) (K L : ℕ)
    (ℰ : Matrix ((A × Fin K) × (B × Fin K)) ((A × Fin K) × (B × Fin K)) ℂ →ₗ[ℂ]
      Matrix (Fin L × ((Fin L × A) × B)) (Fin L × ((Fin L × A) × B)) ℂ) : Prop :=
  IsTPCPM ℰ ∧ IsOneWayLOCC ℰ ∧
    LeftoverQKD.purifiedDist (applyFirst ℰ (mergingInput K ψ)) (mergingTarget L ψ) ≤ ε

/-- The **minimal entanglement cost** of `ε`-error quantum state merging of `ρ_AB` (with
purification `ρ_ABE = |ψ⟩⟨ψ|`): the infimum of the entanglement cost `l^ε = log K − log L`
(Definition 5.1) over all `K, L ≥ 1` and all state merging protocols, in `EReal`
(`−∞` when the costs are unbounded below, e.g. for `ε ≥ 1`). -/
noncomputable def minMergingCost (ψ : (A × B) × E → ℂ) (ε : ℝ) : EReal :=
  sInf {y : EReal | ∃ (K L : ℕ), 0 < K ∧ 0 < L ∧
    ∃ ℰ : Matrix ((A × Fin K) × (B × Fin K)) ((A × Fin K) × (B × Fin K)) ℂ →ₗ[ℂ]
      Matrix (Fin L × ((Fin L × A) × B)) (Fin L × ((Fin L × A) × B)) ℂ,
      IsStateMerging ψ ε K L ℰ ∧ y = ((Real.logb 2 K - Real.logb 2 L : ℝ) : EReal)}

end OneShotDecoupling


