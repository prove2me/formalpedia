-- Prove2me | Definitions.hex_53.hex_96.Def_WernerTwoCopy_Werner
-- name    : WernerTwoCopy_Werner
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:56.232415+00:00
-- url     : https://prove2.me/theorems/5396cd04-b1c4-59ff-9f34-641c42226150
-- title:
--   The flip $F$ and the Werner state $\varrho(d,\alpha)=(I+\alpha F)/(d^2+\alpha d)$
-- statement:
--   Let $E_{ij}=e_ie_j^*$ be the matrix units of $M_d(\mathbb C)$. The **flip** on $\mathbb C^d\otimes\mathbb C^d$ is
--
--   $$
--   F=\sum_{i,j=1}^dE_{ij}\otimes E_{ji},\qquad F(x\otimes y)=y\otimes x ,
--   $$
--
--   and for $\alpha\in[-1,1]$ the **Werner state** is
--
--   $$
--   \varrho(d,\alpha)=\frac{I_{d^2}+\alpha F}{d^2+\alpha d}
--   $$
--
--   (the convention of Pankowski, Piani, Horodecki and Horodecki). These are the states whose two-copy distillability the mission decides.
--
--   **Formalization Note** The definition accepts every real $\alpha$; each statement binds the range $\alpha\in[-1,1]$ (or a subrange) itself. Entrywise, $F_{(a,b),(c,e)}=1$ if $a=e$ and $b=c$, and $0$ otherwise.
-- source:
--   Fraser, Huber, Pozsgay, Vona, On the two-copy distillability of Werner states and a new partial trace inequality, arXiv:2607.24309v1, Eqs. (1)–(2), p. 1

import Mathlib

open Matrix
open scoped ComplexOrder

namespace WernerTwoCopy

/-!
# The flip operator and Werner states

arXiv:2607.24309v1, Eqs. (1)–(2), p. 1. `F = Σ_{i,j} E_ij ⊗ E_ji` on `ℂ^d ⊗ ℂ^d` (so
`F(x ⊗ y) = y ⊗ x`), and `ϱ(d, α) = (I_{d²} + αF)/(d² + αd)`, a state for `α ∈ [−1, 1]`
(convention of Pankowski et al.). The definition accepts every real `α`; statements bind the range.
-/

/-- The flip `F = Σ_{i,j} E_ij ⊗ E_ji` on `ℂ^d ⊗ ℂ^d`, `F_{(a,b),(c,e)} = [a = e ∧ b = c]`, so that
`F(x ⊗ y) = y ⊗ x` (Eq. (1)). -/
def flip (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun i j => if i.1 = j.2 ∧ i.2 = j.1 then 1 else 0

/-- The Werner state `ϱ(d, α) = (I_{d²} + αF)/(d² + αd)` (Eq. (2)); a state for `α ∈ [−1, 1]`. -/
noncomputable def werner (d : ℕ) (α : ℝ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (((d : ℂ) ^ 2 + (α : ℂ) * d)⁻¹) • ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + (α : ℂ) • flip d)

end WernerTwoCopy


