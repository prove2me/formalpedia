-- Prove2me | Definitions.hex_9e.hex_cc.Def_QCloneFan_Broadcast
-- name    : QCloneFan_Broadcast
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:02:20.683376+00:00
-- url     : https://prove2.me/theorems/9ecc573f-2432-525b-88c3-cb000c23d728
-- title:
--   Broadcasting of a set of states (Sec. II.B) and local / unilocal broadcasting of correlations (Sec. II.C)
-- statement:
--   # Broadcasting of states and of correlations (Sec. II.B–II.C, pp. 9–11)
--
--   arXiv:1301.2956v4, Sec. II.B (p. 9) and Sec. II.C (pp. 10–11).
--
--   * `Broadcasts E τ σ` — the channel `E` on `AB` (input system `A` and blank `B`, both copies of
--     `H`) broadcasts the family `σ`: `Tr_a E(σ_k ⊗ τ) = Tr_b E(σ_k ⊗ τ) = σ_k` for every `k`.
--   * `IsBroadcastable σ` — some blank state `τ` and some channel `E` (finite normalized Kraus family)
--     broadcast `σ`. An ancilla adds nothing (Stinespring): a channel on `AB ⊗ ancilla` followed by the
--     trace over the ancilla is a channel on `AB`.
--   * `IsUnilocalCorrBroadcast ρ` — the correlation of `ρ_ab` is locally broadcast by party `a`: a
--     channel `E_a : S(H_a) → S(H_{a1} ⊗ H_{a2})` with `I(ρ_{a1 b}) = I(ρ_{a2 b}) = I(ρ_ab)`.
--   * `IsLocalCorrBroadcast ρ` — local broadcasting of the correlation: channels `E_a`, `E_b` with
--     `I(ρ_{a1 b1}) = I(ρ_{a2 b2}) = I(ρ_ab)`.
--
--   The output systems `H_{a1}, H_{a2}, H_{b1}, H_{b2}` are arbitrary finite-dimensional spaces
--   `ℂ^{n}` (the paper does not fix them). `QFairEx.kronMap Φ Ψ` is the tensor product of maps on
--   matrices, so `kronMap E_a id` is `E_a ⊗ I_b` on entangled inputs.
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. II.B-II.C, pp. 9-11

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

/-!
# Broadcasting of states and of correlations (Sec. II.B–II.C, pp. 9–11)

arXiv:1301.2956v4, Sec. II.B (p. 9) and Sec. II.C (pp. 10–11).

* `Broadcasts E τ σ` — the channel `E` on `AB` (input system `A` and blank `B`, both copies of
  `H`) broadcasts the family `σ`: `Tr_a E(σ_k ⊗ τ) = Tr_b E(σ_k ⊗ τ) = σ_k` for every `k`.
* `IsBroadcastable σ` — some blank state `τ` and some channel `E` (finite normalized Kraus family)
  broadcast `σ`. An ancilla adds nothing (Stinespring): a channel on `AB ⊗ ancilla` followed by the
  trace over the ancilla is a channel on `AB`.
* `IsUnilocalCorrBroadcast ρ` — the correlation of `ρ_ab` is locally broadcast by party `a`: a
  channel `E_a : S(H_a) → S(H_{a1} ⊗ H_{a2})` with `I(ρ_{a1 b}) = I(ρ_{a2 b}) = I(ρ_ab)`.
* `IsLocalCorrBroadcast ρ` — local broadcasting of the correlation: channels `E_a`, `E_b` with
  `I(ρ_{a1 b1}) = I(ρ_{a2 b2}) = I(ρ_ab)`.

The output systems `H_{a1}, H_{a2}, H_{b1}, H_{b2}` are arbitrary finite-dimensional spaces
`ℂ^{n}` (the paper does not fix them). `QFairEx.kronMap Φ Ψ` is the tensor product of maps on
matrices, so `kronMap E_a id` is `E_a ⊗ I_b` on entangled inputs.
-/

noncomputable section

namespace QCloneFan

open Matrix
open scoped Kronecker

/-- Sec. II.B, p. 9: `E` broadcasts the family `σ` from the blank `τ`:
`Tr_a E(σ_k ⊗ τ) = σ_k` and `Tr_b E(σ_k ⊗ τ) = σ_k` for every `k`. -/
def Broadcasts {n : Type} [Fintype n] [DecidableEq n] {ι : Type*}
    (E : QAlgorithms.Superop (n × n) (n × n)) (τ : Matrix n n ℂ) (σ : ι → Matrix n n ℂ) : Prop :=
  ∀ k, QAlgorithms.traceLeft (E (σ k ⊗ₖ τ)) = σ k ∧ QAlgorithms.traceRight (E (σ k ⊗ₖ τ)) = σ k

/-- Sec. II.B, p. 9: the family `σ` is broadcastable: some blank density matrix `τ` and some
quantum operation `E` on `AB` broadcast it. -/
def IsBroadcastable {n : Type} [Fintype n] [DecidableEq n] {ι : Type*}
    (σ : ι → Matrix n n ℂ) : Prop :=
  ∃ (τ : Matrix n n ℂ) (E : QAlgorithms.Superop (n × n) (n × n)),
    QAlgorithms.IsDensityMatrix τ ∧ QAlgorithms.IsChannel E ∧ Broadcasts E τ σ

/-- `ρ_{a1 c} = Tr_{a2} σ` for `σ` on `(a1 × a2) × c`. -/
def dropSecond {α β γ : Type*} [Fintype β] (X : Matrix ((α × β) × γ) ((α × β) × γ) ℂ) :
    Matrix (α × γ) (α × γ) ℂ :=
  Matrix.of fun p q => ∑ y, X ((p.1, y), p.2) ((q.1, y), q.2)

/-- `ρ_{a2 c} = Tr_{a1} σ` for `σ` on `(a1 × a2) × c`. -/
def dropFirst {α β γ : Type*} [Fintype α] (X : Matrix ((α × β) × γ) ((α × β) × γ) ℂ) :
    Matrix (β × γ) (β × γ) ℂ :=
  Matrix.of fun p q => ∑ x, X ((x, p.1), p.2) ((x, q.1), q.2)

/-- `ρ_{a1 b1} = Tr_{a2 b2} σ` for `σ` on `(a1 × a2) × (b1 × b2)`. -/
def firstCopies {α₁ α₂ β₁ β₂ : Type*} [Fintype α₂] [Fintype β₂]
    (X : Matrix ((α₁ × α₂) × (β₁ × β₂)) ((α₁ × α₂) × (β₁ × β₂)) ℂ) :
    Matrix (α₁ × β₁) (α₁ × β₁) ℂ :=
  Matrix.of fun p q => ∑ x, ∑ y, X ((p.1, x), (p.2, y)) ((q.1, x), (q.2, y))

/-- `ρ_{a2 b2} = Tr_{a1 b1} σ` for `σ` on `(a1 × a2) × (b1 × b2)`. -/
def secondCopies {α₁ α₂ β₁ β₂ : Type*} [Fintype α₁] [Fintype β₁]
    (X : Matrix ((α₁ × α₂) × (β₁ × β₂)) ((α₁ × α₂) × (β₁ × β₂)) ℂ) :
    Matrix (α₂ × β₂) (α₂ × β₂) ℂ :=
  Matrix.of fun p q => ∑ x, ∑ y, X ((x, p.1), (y, p.2)) ((x, q.1), (y, q.2))

/-- Sec. II.C, p. 11: the correlation in `ρ_ab` is locally broadcast by party `a`: some quantum
operation `E_a : S(H_a) → S(H_{a1} ⊗ H_{a2})` (finite output systems `ℂ^{n₁}`, `ℂ^{n₂}`) gives
`ρ_{a1 a2 b} = (E_a ⊗ I_b) ρ_ab` with `I(ρ_{a1 b}) = I(ρ_{a2 b}) = I(ρ_ab)`. -/
def IsUnilocalCorrBroadcast {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) : Prop :=
  ∃ (n₁ n₂ : ℕ) (E : QAlgorithms.Superop a (Fin n₁ × Fin n₂)), QAlgorithms.IsChannel E ∧
    mutualInfo (dropSecond (QFairEx.kronMap E (fun X : Matrix b b ℂ => X) ρ)) = mutualInfo ρ ∧
    mutualInfo (dropFirst (QFairEx.kronMap E (fun X : Matrix b b ℂ => X) ρ)) = mutualInfo ρ

/-- Sec. II.C, p. 11: the correlation in `ρ_ab` is locally broadcast: quantum operations
`E_a : S(H_a) → S(H_{a1} ⊗ H_{a2})` and `E_b : S(H_b) → S(H_{b1} ⊗ H_{b2})` (finite output systems)
give `ρ_{a1 a2 b1 b2} = (E_a ⊗ E_b) ρ_ab` with `I(ρ_{a1 b1}) = I(ρ_{a2 b2}) = I(ρ_ab)`. -/
def IsLocalCorrBroadcast {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) : Prop :=
  ∃ (n₁ n₂ m₁ m₂ : ℕ) (Ea : QAlgorithms.Superop a (Fin n₁ × Fin n₂))
    (Eb : QAlgorithms.Superop b (Fin m₁ × Fin m₂)),
    QAlgorithms.IsChannel Ea ∧ QAlgorithms.IsChannel Eb ∧
    mutualInfo (firstCopies (QFairEx.kronMap Ea Eb ρ)) = mutualInfo ρ ∧
    mutualInfo (secondCopies (QFairEx.kronMap Ea Eb ρ)) = mutualInfo ρ

end QCloneFan


