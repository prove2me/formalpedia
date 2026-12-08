-- Prove2me | Definitions.hex_d3.hex_9c.Def_RainsStrongConverse_Examples
-- name    : RainsStrongConverse_Examples
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:41.183832+00:00
-- url     : https://prove2.me/theorems/d39c538d-2070-5daa-82bf-c72350dc4ac2
-- title:
--   Generalized dephasing channels (82) and erasure channels (100)
-- statement:
--   * **Generalized dephasing channel** (82): for a positive integer $d$, an environment $H_E=\mathbb C^e$ and arbitrary (not necessarily orthogonal) unit vectors $|\psi_x\rangle_E$, $x=0,\dots,d-1$, the channel on $A=B=\mathbb C^d$ with isometric extension $U=\sum_x|x\rangle_B\langle x|_A\otimes|\psi_x\rangle_E$, i.e. $\mathcal N(\rho)=\operatorname{tr}_E(U\rho U^\dagger)$. Its action is (5): $\mathcal N(\rho)=\sum_{x,y}\langle x|\rho|y\rangle\langle\psi_y|\psi_x\rangle|x\rangle\langle y|$, which is how it is defined here, as the linear map $|x\rangle\langle y|\mapsto\langle\psi_y|\psi_x\rangle|x\rangle\langle y|$.
--   * **Erasure channel** (100) with erasure probability $p$: the output system is $B=A\oplus\mathbb C|e\rangle$ (indices of $A$ plus one erasure flag $e$) and $\mathcal N(X)=(1-p)\,\iota X\iota^\dagger+p\operatorname{tr}(X)|e\rangle\langle e|$, with $\iota$ the canonical isometric embedding of $A$ into $B$; on states this is $(1-p)\rho_B+p|e\rangle\langle e|$.
--
--   **Formalization Note** The bases $\{|x\rangle_A\}$, $\{|x\rangle_B\}$ are the standard bases; any other choice is unitarily equivalent and changes none of the quantities in the paper. The erasure channel uses the canonical embedding; another isometric embedding gives a unitarily equivalent output and the same capacities.
-- source:
--   Tomamichel, Wilde, Winter, Strong Converse Rates for Quantum Communication, arXiv:1406.2946v4, Eq. (5), p. 2; Eq. (82), p. 9; Eq. (100), p. 10

import Mathlib
import Definitions.hex_6f.hex_27.Def_RainsStrongConverse_Channels

open Matrix
open scoped ComplexOrder

noncomputable section

namespace RainsStrongConverse

/-!
# Generalized dephasing channels and erasure channels

Tomamichel, Wilde, Winter, arXiv:1406.2946v4: Eq. (5), p. 2, and Eq. (82), p. 9 (generalized
dephasing channels); Eq. (100), p. 10 (erasure channels).

* **Generalized dephasing channel** with parameters `d` and unit vectors `|ψ_x⟩ ∈ H_E = ℂ^e`
  (`x = 0, …, d−1`, arbitrary, not necessarily orthogonal): the channel `ρ ↦ Tr_E(U ρ U†)` of the
  isometry `U = Σ_x |x⟩_B⟨x|_A ⊗ |ψ_x⟩_E` (82), whose action is (5)
  `N(ρ) = Σ_{x,y} ⟨x|ρ|y⟩ ⟨ψ_y|ψ_x⟩ |x⟩⟨y|`, i.e. `N(ρ)_{xy} = ρ_{xy} ⟨ψ_y|ψ_x⟩`.
* **Erasure channel** with erasure probability `p` (100): `B = A ⊕ ℂ|e⟩`, realized as the index
  type `Option a` (`some x ↦ |x⟩`, `none ↦ |e⟩`), and `N(ρ) = (1 − p) ι ρ ι† + p tr(ρ) |e⟩⟨e|`
  with `ι` the canonical isometric embedding `|x⟩ ↦ |some x⟩`; on states this is
  `(1 − p) ρ_B + p |e⟩⟨e|`.
-/

variable {a e : Type} [Fintype a] [DecidableEq a] [Fintype e] [DecidableEq e]

/-- The generalized dephasing channel (5)/(82) on `A = B = ℂ^d` with environment vectors
`ψ x ∈ ℂ^e`: `N(ρ)_{xy} = ρ_{xy} ⟨ψ_y|ψ_x⟩`, which is `Tr_E(U ρ U†)` for
`U = Σ_x |x⟩_B⟨x|_A ⊗ |ψ_x⟩_E`. -/
def dephasingChannel {d : ℕ} (ψ : Fin d → e → ℂ) : QMap (Fin d) (Fin d) :=
  ofKernel fun x y => (star (ψ y) ⬝ᵥ ψ x) • Matrix.single x y 1

/-- The erasure channel (100) with erasure probability `p`, from `ℂ^a` to `ℂ^a ⊕ ℂ|e⟩`
(`Option a`, erasure flag `none`): `X ↦ (1 − p) ι X ι† + p tr(X) |e⟩⟨e|`. -/
def erasureChannel (p : ℝ) : QMap a (Option a) :=
  ofKernel fun x y =>
    ((1 - p : ℝ) : ℂ) • Matrix.single (some x) (some y) 1 +
      (if x = y then ((p : ℝ) : ℂ) else 0) • Matrix.single none none 1

end RainsStrongConverse


