-- Prove2me | Definitions.hex_13.hex_f3.Def_FullyConnectedAreaLaw_Symmetric
-- name    : FullyConnectedAreaLaw_Symmetric
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:24:15.089503+00:00
-- url     : https://prove2.me/theorems/13f3af87-e342-5696-936e-b6daeeb93b05
-- title:
--   Site permutations P_π, uniform Hamiltonians and the symmetric subspace Sym^n(ℂ^d)
-- statement:
--   1. $P_\pi(|v_1\rangle\otimes\cdots\otimes|v_n\rangle)=|v_{\pi^{-1}(1)}\rangle\otimes\cdots\otimes|v_{\pi^{-1}(n)}\rangle$ (S.182).
--   2. $H$ is uniform all-to-all if $[H,P_\pi]=0$ for every $\pi\in S_n$ (Definition 2, (S.181)); $n>d$ is a hypothesis of each statement that uses it.
--   3. $\mathrm{Sym}^n(\mathbb C^d)=\{\psi:P_\pi\psi=\psi\ \forall\pi\in S_n\}$ (S.187).
-- source:
--   D. Kim and T. Kuwahara, Quantum complexity and generalized area law in fully connected models, arXiv:2411.02140v3, Definition 2, Eqs. (S.181)-(S.182), SI p. 20 (PDF 31); Eq. (S.187), SI p. 20 (PDF 31)

import Mathlib
import Definitions.hex_7c.hex_06.Def_FullyConnectedAreaLaw_Basic

set_option autoImplicit false

open scoped BigOperators Matrix

noncomputable section

namespace FullyConnectedAreaLaw

/-!
# Site permutations, uniform (permutation-invariant) Hamiltonians and the symmetric subspace

D. Kim and T. Kuwahara, arXiv:2411.02140v3, Definition 2, Eqs. (S.181)-(S.182), SI p. 20
(PDF 31); Lemma 4, Eq. (S.187), SI p. 20 (PDF 31).

**Formalization Note.** `P_π(|v₁⟩ ⊗ ⋯ ⊗ |vₙ⟩) = |v_{π⁻¹(1)}⟩ ⊗ ⋯ ⊗ |v_{π⁻¹(n)}⟩` maps the basis
configuration `x` to `x ∘ π⁻¹`; as a matrix, `(P_π)_{y x} = [y = x ∘ π⁻¹]`. `H` is uniform when
`[H, P_π] = 0` for every `π ∈ S_n` (Definition 2 also asks `n > d`; that is a hypothesis of each
statement). `Sym^n(ℂ^d) = {ψ : P_π ψ = ψ ∀π}` (Eq. (S.187)).
-/

open Classical

/-- The site-permutation operator `P_π` (Eq. (S.182)): `P_π |x⟩ = |x ∘ π⁻¹⟩`. -/
def permOp {n d : ℕ} (π : Equiv.Perm (Fin n)) : Op n d :=
  fun y x => if y = x ∘ π.symm then 1 else 0

/-- `H` is uniform all-to-all (Definition 2, Eq. (S.181)): `[H, P_π] = 0` for all `π ∈ S_n`. -/
def IsUniform {n d : ℕ} (H : Op n d) : Prop :=
  ∀ π : Equiv.Perm (Fin n), H * permOp π = permOp π * H

/-- The totally symmetric subspace `Sym^n(ℂ^d) := {ψ ∈ ℋ : P_π ψ = ψ ∀ π ∈ S_n}` (Eq. (S.187)). -/
def symSubspace (n d : ℕ) : Submodule ℂ (Vec n d) :=
  ⨅ π : Equiv.Perm (Fin n), LinearMap.ker (Matrix.toLin' (permOp (d := d) π) - LinearMap.id)

end FullyConnectedAreaLaw


