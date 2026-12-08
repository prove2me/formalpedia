-- Prove2me | Definitions.hex_15.hex_96.Def_EmbSelfTest_Embezzlement
-- name    : EmbSelfTest_Embezzlement
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:26.97521+00:00
-- url     : https://prove2.me/theorems/15968ee5-63d1-548e-a714-8046d339698d
-- title:
--   Exact embezzlement protocols: operator formulation (Definition 2.9) and abstract-state formulation (Definition 2.10)
-- statement:
--   Standing assumption of Section 2.3: $d\ge2$ and $|\varphi\rangle=\sum_{i=0}^{d-1}\alpha_i\,e_i\otimes e_i\in\mathbb C^d\otimes\mathbb C^d$ with real $\alpha_i$, $\sum_i\alpha_i^2=1$.
--
--   **Definition 2.9.** An exact embezzlement protocol for $\varphi$ (operator formulation) is a Hilbert space $\hat H$, unitaries $V_A\in B(\mathbb C^d\otimes\hat H)$ and $V_B\in B(\hat H\otimes\mathbb C^d)$ and a unit vector $\Psi\in\hat H$ with $[V_A\otimes1_d,1_d\otimes V_B]=0$ on $\mathbb C^d\otimes\hat H\otimes\mathbb C^d$ and
--   $$(V_A\otimes1_d)(1_d\otimes V_B)(e_0\otimes\Psi\otimes e_0)=\sum_i\alpha_i\,e_i\otimes\Psi\otimes e_i .$$
--
--   **Definition 2.10.** For unital C$^*$-algebras $\mathcal A,\mathcal B$ and a state $f$ on $\mathcal A\otimes_{\max}\mathcal B$, an exact embezzlement protocol via $f$ is $r\in\mathcal A^d$, $t\in\mathcal B^d$ with $\sum_ir_i^*r_i\le1_{\mathcal A}$, $\sum_it_i^*t_i\le1_{\mathcal B}$ and $f(r_i\otimes t_j)=\delta_{ij}\alpha_i$.
--
--   **Formalization Note** A vector of $\mathbb C^d\otimes\hat H$ is the family of its $\hat H$-components (`PiLp 2`), so $V_A$, $V_B$ are operators on $\ell^2(\{0,\dots,d-1\};\hat H)$; a vector of $\mathbb C^d\otimes\hat H\otimes\mathbb C^d$ is a family $v_{ac}\in\hat H$. $\mathcal A\otimes_{\max}\mathcal B$ is a presentation `IsMaxTensor ιA ιB`, $r_i\otimes t_j=\iota_A(r_i)\iota_B(t_j)$, and $x\le1$ means $1-x=b^*b$ for some $b$. Naming $e_0$ uses `[NeZero d]`.
-- source:
--   Connor Paddock, Simon Schmidt, A commuting operator self-test for exact entanglement embezzlement, arXiv:2609.38083v2, Section 2.3, Definitions 2.9–2.10, p. 10

import Mathlib
import Definitions.hex_f9.hex_8e.Def_EmbSelfTest_POVMAlg

/-!
Exact embezzlement of entanglement protocols in the operator formulation (Definition 2.9) and in
the abstract-state formulation (Definition 2.10) (Paddock–Schmidt, arXiv:2609.38083v2,
Section 2.3, p. 10).

Standing assumption of Section 2.3 (p. 10): `d ≥ 2` and the target is
`|φ⟩ = Σ_{i=0}^{d-1} α_i |e_i⟩ ⊗ |e_i⟩ ∈ ℂ^d ⊗ ℂ^d` with real `α_i` and `Σ α_i² = 1`; it is
recorded by `α : Fin d → ℝ`. The theorems carry `2 ≤ d` and `Σ α_i² = 1` as hypotheses; the
index `0` of `e_0` needs `[NeZero d]`.

Conventions.
* A vector of `ℂ^d ⊗ Ĥ` (or of `Ĥ ⊗ ℂ^d`) is the family `(v_j)_{j < d}` of its `Ĥ`-components,
  `Σ_j e_j ⊗ v_j`; with the `ℓ²` norm this is `PiLp 2 (fun _ : Fin d => Ĥ)`, so
  `V_A ∈ B(ℂ^d ⊗ Ĥ)` and `V_B ∈ B(Ĥ ⊗ ℂ^d)` are bounded operators on that space.
* A vector of `ℂ^d ⊗ Ĥ ⊗ ℂ^d` is the family `v a c ∈ Ĥ` with `v = Σ_{a,c} e_a ⊗ v a c ⊗ e_c`;
  `V_A ⊗ 1_d` acts on the first two factors and `1_d ⊗ V_B` on the last two.
* A state on `A ⊗_max B` is a state on a presentation `(C, ιA, ιB)` of the maximal tensor product
  (`IsMaxTensor`), and `f(r_i ⊗ t_j) = f(ιA r_i · ιB t_j)`; `x ≤ 1` in a C*-algebra means
  `1 - x ≥ 0`, i.e. `IsPos (1 - x)`.
-/

namespace EmbSelfTest

open scoped InnerProductSpace

universe u

section Operator

variable {d : ℕ} {Hh : Type*} [NormedAddCommGroup Hh] [InnerProductSpace ℂ Hh] [CompleteSpace Hh]

/-- `V_A ⊗ 1_d` on `ℂ^d ⊗ Ĥ ⊗ ℂ^d`: `((V_A ⊗ 1_d) v) a c = (V_A (v · c))_a`. -/
def ampA (VA : PiLp 2 (fun _ : Fin d => Hh) →L[ℂ] PiLp 2 (fun _ : Fin d => Hh))
    (v : Fin d → Fin d → Hh) : Fin d → Fin d → Hh :=
  fun a c => VA (WithLp.toLp 2 fun a' => v a' c) a

/-- `1_d ⊗ V_B` on `ℂ^d ⊗ Ĥ ⊗ ℂ^d`: `((1_d ⊗ V_B) v) a c = (V_B (v a ·))_c`. -/
def ampB (VB : PiLp 2 (fun _ : Fin d => Hh) →L[ℂ] PiLp 2 (fun _ : Fin d => Hh))
    (v : Fin d → Fin d → Hh) : Fin d → Fin d → Hh :=
  fun a c => VB (WithLp.toLp 2 fun c' => v a c') c

/-- Exact embezzlement protocol for `|φ⟩ = Σ α_i e_i ⊗ e_i` in the operator formulation
(Definition 2.9, p. 10): unitaries `V_A ∈ B(ℂ^d ⊗ Ĥ)`, `V_B ∈ B(Ĥ ⊗ ℂ^d)` and a catalyst
state (unit vector) `Ψ ∈ Ĥ` with `[V_A ⊗ 1_d, 1_d ⊗ V_B] = 0` and (2.2)
`(V_A ⊗ 1_d)(1_d ⊗ V_B)(e_0 ⊗ Ψ ⊗ e_0) = Σ_i α_i e_i ⊗ Ψ ⊗ e_i`. -/
def IsOperatorProtocol [NeZero d] (α : Fin d → ℝ)
    (VA VB : PiLp 2 (fun _ : Fin d => Hh) →L[ℂ] PiLp 2 (fun _ : Fin d => Hh)) (Ψ : Hh) : Prop :=
  VA ∈ unitary (PiLp 2 (fun _ : Fin d => Hh) →L[ℂ] PiLp 2 (fun _ : Fin d => Hh)) ∧
  VB ∈ unitary (PiLp 2 (fun _ : Fin d => Hh) →L[ℂ] PiLp 2 (fun _ : Fin d => Hh)) ∧
  ‖Ψ‖ = 1 ∧
  (∀ v : Fin d → Fin d → Hh, ampA VA (ampB VB v) = ampB VB (ampA VA v)) ∧
  ampA VA (ampB VB (fun a c => if a = 0 ∧ c = 0 then Ψ else 0)) =
    fun a c => if a = c then (α a : ℂ) • Ψ else 0

end Operator

/-- Exact embezzlement protocol for `|φ⟩ = Σ α_i e_i ⊗ e_i` via the state `f` on `A ⊗_max B`
(Definition 2.10, p. 10): `(C, ιA, ιB)` is `A ⊗_max B`, `f` is a state on it, and
`R = (r_0, …, r_{d-1}) ∈ A^d`, `T = (t_0, …, t_{d-1}) ∈ B^d` satisfy (2.4)
`Σ_i r_i^* r_i ≤ 1_A`, `Σ_i t_i^* t_i ≤ 1_B` and (2.5) `f(r_i ⊗ t_j) = δ_ij α_i`. -/
def IsAbstractProtocol {d : ℕ} (α : Fin d → ℝ) {A' B' C : Type u} [CStarAlgebra A']
    [CStarAlgebra B'] [CStarAlgebra C] (ιA : A' →⋆ₐ[ℂ] C) (ιB : B' →⋆ₐ[ℂ] C) (f : C →ₗ[ℂ] ℂ)
    (r : Fin d → A') (t : Fin d → B') : Prop :=
  IsMaxTensor ιA ιB ∧ ExactEmbezzlement.IsState f ∧
  IsPos (1 - ∑ i, star (r i) * r i) ∧ IsPos (1 - ∑ i, star (t i) * t i) ∧
  ∀ i j, f (ιA (r i) * ιB (t j)) = if i = j then (α i : ℂ) else 0

end EmbSelfTest


