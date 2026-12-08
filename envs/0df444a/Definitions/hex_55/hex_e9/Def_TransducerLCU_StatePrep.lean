-- Prove2me | Definitions.hex_55.hex_e9.Def_TransducerLCU_StatePrep
-- name    : TransducerLCU_StatePrep
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:33.513834+00:00
-- url     : https://prove2.me/theorems/55e921fc-82e9-5932-b698-ac379570715e
-- title:
--   Heralded state preparation up to a global phase (output convention for the linear-systems problem)
-- statement:
--   A unitary $W$ on $\mathrm{ancilla}\otimes\mathrm{system}$, started in $|0\rangle|0\rangle$, **prepares $|\tilde x\rangle$ to error $\eta$ from the target $x$** when the following holds. Let $v=(\langle0|\otimes I)W|0\rangle|0\rangle$ be the post-selected branch. It succeeds with probability $\|v\|^2\ge1/2$, and the normalized output $|\tilde x\rangle=v/\|v\|$ satisfies $\||\tilde x\rangle-e^{i\theta}x\|\le\eta$ for some real $\theta$.
--
--   This is the reading of "prepare a quantum state $|\tilde x\rangle$ such that $\||\tilde x\rangle-|x\rangle\|\le\epsilon$" (Section 5.3, Eq. (224)): heralded preparation with constant success probability, global phase free.
-- source:
--   arXiv:2609.40073v1, Section 5.3, Eqs. (223)-(224), p. 35

import Mathlib
import Definitions.hex_a9.hex_b1.Def_TransducerLCU_Transducer

open Matrix

noncomputable section

namespace TransducerLCU

/-!
# Heralded state preparation (output convention for the linear-systems problem)

arXiv:2609.40073v1, Section 5.3, Eqs. (223)–(224), p. 35 ("prepare a quantum state `|x̃⟩` such that
`‖|x̃⟩ − |x⟩‖ ≤ ϵ`").

A unitary `W` on `Anc × Sys` started in `|a0⟩|s0⟩` **prepares `|x̃⟩` heralded, to error `η`, up to
global phase, from target `x`** when the post-selected branch
`v = (⟨a0| ⊗ I) W |a0⟩|s0⟩` has success probability `‖v‖² ≥ 1/2` and the normalized output
`|x̃⟩ = v/‖v‖` satisfies `‖|x̃⟩ − e^{iθ} x‖ ≤ η` for some real `θ`.
-/

/-- Heralded preparation of `x` to error `η` up to a global phase, with success probability at
least `1/2`. -/
def HeraldedPrep {Anc Sys : Type} [Fintype Sys] (W : Matrix (Anc × Sys) (Anc × Sys) ℂ)
    (a0 : Anc) (s0 : Sys) (x : Sys → ℂ) (η : ℝ) : Prop :=
  let v : Sys → ℂ := fun s => W (a0, s) (a0, s0)
  1 / 2 ≤ vnorm v ^ 2 ∧
    ∃ θ : ℝ, vnorm (fun s => v s / (vnorm v : ℂ) - Complex.exp (θ * Complex.I) * x s) ≤ η

end TransducerLCU


