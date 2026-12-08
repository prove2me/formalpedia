-- Prove2me | Definitions.hex_73.hex_15.Def_PauliPureTomo_condState
-- name    : PauliPureTomo_condState
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:33.981134+00:00
-- url     : https://prove2.me/theorems/7315f74e-edde-5e27-8f8f-d87512a4be3f
-- title:
--   The binary tree of a pure state: $p_x$, $|\psi_x\rangle$, $\varepsilon_x$ and gluing
-- statement:
--   Let $|\psi\rangle$ be an $n$-qubit vector and $x\in\{0,1\}^{\ell}$ a node of the complete binary tree of depth $n$, $\ell\le n$. Then (Eq. (3), p. 7, and Eq. (4), p. 8)
--
--   - $p_x=\Pr[\text{measuring the first }\ell\text{ qubits gives }x]=\|(\langle x|\otimes I)|\psi\rangle\|^2$;
--   - when $p_x>0$, $|\psi_x\rangle=(\langle x|\otimes I)|\psi\rangle/\sqrt{p_x}$, a state on the remaining $n-\ell$ qubits, so that $|\psi_x\rangle=\alpha_{x0}|0\rangle|\psi_{x0}\rangle+\alpha_{x1}|1\rangle|\psi_{x1}\rangle$ with $|\alpha_{xb}|^2=p_{xb}/p_x$ (up to phases);
--   - $\varepsilon_x=\varepsilon/(2^{\ell}p_x)$.
--
--   **Gluing**: $a_0|0\rangle\otimes|\varphi_0\rangle+a_1|1\rangle\otimes|\varphi_1\rangle$, the new qubit first. For an $(m+1)$-qubit vector $\psi$ the **branch weight** is $w_b=\|(\langle b|\otimes I)\psi\|^2$ and the **normalized branch** is $(\langle b|\otimes I)\psi/\sqrt{w_b}$ (for $\psi=|\psi_x\rangle$: $w_b=p_{xb}/p_x$ and the branch is $|\psi_{xb}\rangle$ up to phase).
--
--   **Formalization Note** Nodes are indexed by the number $k=n-\ell$ of remaining qubits: a node is `x : Fin (n - k) → Bool` and $|\psi_x\rangle$ is `condState ψ k x`. The conditional state and $\varepsilon_x$ are meaningful only for $p_x>0$, and every statement using them assumes $0<p_x$; this is the paper's $\varepsilon_x=+\infty$ convention, under which statements about nodes with $p_x=0$ are vacuous.
-- source:
--   Grewal, Gupta, He, Sen, Singhal, Nearly Time-Optimal Pure State Tomography with Pauli Measurements, arXiv:2601.04444v2, Eq. (3), p. 7; Eq. (4), p. 8

import Mathlib
import Definitions.hex_1e.hex_6a.Def_PauliPureTomo_dF

/-!
# The binary-tree decomposition: `p_x`, `|ψ_x⟩`, `ε_x` and gluing

Grewal, Gupta, He, Sen, Singhal, arXiv:2601.04444v2, Eq. (3) (p. 7) and Eq. (4) (p. 8).

Nodes are indexed by the number `k` of remaining qubits: a node at level `ℓ = n − k` is a
prefix `x ∈ {0,1}^{n−k}` (`k ≤ n`). For such a prefix of an `n`-qubit vector `ψ`:
* `prefixWeight ψ x = p_x = ‖(⟨x| ⊗ I)|ψ⟩‖²`, the probability that measuring the first `ℓ` qubits
  in the computational basis gives `x`;
* `condState ψ k x = |ψ_x⟩ = (⟨x| ⊗ I)|ψ⟩ / √p_x` on the remaining `k` qubits (meaningful only
  when `p_x > 0`; every statement using it carries `0 < p_x`);
* `epsNode ε ψ x = ε_x = ε / (2^ℓ p_x)` (Eq. (4); used only when `p_x > 0`).

`glue a₀ a₁ φ₀ φ₁ = a₀|0⟩⊗|φ₀⟩ + a₁|1⟩⊗|φ₁⟩` (Eq. (3)); the new qubit is the first one.
For an `(m+1)`-qubit vector `ψ`, `branchWeight ψ b = ‖(⟨b|⊗I)ψ‖²` and `branchState ψ b` is the
normalized branch, so that `ψ = glue (√w₀) (√w₁) ψ₀ ψ₁` up to the phases of the branches
(the abstract form of Eq. (3) with `w_b = p_{xb}/p_x`).
-/

set_option autoImplicit false
open scoped BigOperators ComplexConjugate Matrix ComplexOrder
noncomputable section

namespace PauliPureTomo

open LindbladTolerant.Testing

/-- `y` starts with the prefix `x` (the first `ℓ` qubits of `y` are `x`). -/
def HasPrefix {n ℓ : ℕ} (x : Fin ℓ → Bool) (y : Qubits n) : Prop :=
  ∀ i : Fin ℓ, ∀ h : i.val < n, y ⟨i.val, h⟩ = x i

/-- `p_x`: the probability that measuring the first `ℓ` qubits of `ψ` gives `x`. -/
def prefixWeight {n ℓ : ℕ} (ψ : Vec n) (x : Fin ℓ → Bool) : ℝ := by
  classical
  exact ∑ y, if HasPrefix x y then Complex.normSq (ψ y) else 0

/-- The basis string `x z` of `n` qubits: prefix `x` on the first `n − k` qubits, `z` on the
last `k`. -/
def join {n k : ℕ} (x : Fin (n - k) → Bool) (z : Qubits k) : Qubits n :=
  fun i => if h : i.val < n - k then x ⟨i.val, h⟩ else z ⟨i.val - (n - k), by omega⟩

/-- `|ψ_x⟩ = (⟨x| ⊗ I)|ψ⟩ / √p_x` on the remaining `k` qubits (Eq. (3)). -/
def condState {n : ℕ} (ψ : Vec n) (k : ℕ) (x : Fin (n - k) → Bool) : Vec k :=
  fun z => ψ (join x z) / (Real.sqrt (prefixWeight ψ x) : ℂ)

/-- Eq. (4): `ε_x = ε / (2^ℓ p_x)`. -/
def epsNode {n ℓ : ℕ} (ε : ℝ) (ψ : Vec n) (x : Fin ℓ → Bool) : ℝ :=
  ε / ((2 : ℝ) ^ ℓ * prefixWeight ψ x)

/-- Eq. (3): `a₀|0⟩⊗|φ₀⟩ + a₁|1⟩⊗|φ₁⟩` on `m + 1` qubits (the new qubit first). -/
def glue {m : ℕ} (a₀ a₁ : ℂ) (φ₀ φ₁ : Vec m) : Vec (m + 1) :=
  fun z => if z 0 = false then a₀ * φ₀ (Fin.tail z) else a₁ * φ₁ (Fin.tail z)

/-- The unnormalized branch `(⟨b| ⊗ I)|ψ⟩` of an `(m+1)`-qubit vector. -/
def branchVec {m : ℕ} (ψ : Vec (m + 1)) (b : Bool) : Vec m := fun z => ψ (Fin.cons b z)

/-- The branch weight `w_b = ‖(⟨b| ⊗ I)|ψ⟩‖²` (`= p_{xb}/p_x` when `ψ = |ψ_x⟩`). -/
def branchWeight {m : ℕ} (ψ : Vec (m + 1)) (b : Bool) : ℝ :=
  ∑ z, Complex.normSq (branchVec ψ b z)

/-- The normalized branch `|ψ_b⟩ = (⟨b| ⊗ I)|ψ⟩ / √w_b` (used only when `w_b > 0`). -/
def branchState {m : ℕ} (ψ : Vec (m + 1)) (b : Bool) : Vec m :=
  fun z => branchVec ψ b z / (Real.sqrt (branchWeight ψ b) : ℂ)

end PauliPureTomo


