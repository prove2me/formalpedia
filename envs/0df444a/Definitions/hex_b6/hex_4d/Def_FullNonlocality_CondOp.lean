-- Prove2me | Definitions.hex_b6.hex_4d.Def_FullNonlocality_CondOp
-- name    : FullNonlocality_CondOp
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:40:14.886027+00:00
-- url     : https://prove2.me/theorems/b64d3087-c15c-598c-a6e2-52365d723e49
-- title:
--   Bob's unnormalized conditional operator $\operatorname{Tr}_A[(E\otimes\mathbb 1)\rho_{AB}]$ (Sec. III, Eq. (13), p. 4)
-- statement:
--   For a bipartite operator $\rho_{AB}$ on $\mathbb C^{\iota_A}\otimes\mathbb C^{\iota_B}$ and an operator $E$ on Alice's system, Bob's **conditional operator** is the partial trace over Alice's system
--   $$\operatorname{Tr}_A[(E\otimes\mathbb 1)\rho_{AB}],\qquad \big(\operatorname{Tr}_A[X]\big)_{b b'}=\sum_{a}X_{(a,b),(a,b')}.$$
--   When Alice's outcome $a$ for setting $x$ has probability $p(a|x)=\operatorname{Tr}[(A_{a|x}\otimes\mathbb 1)\rho_{AB}]>0$, Bob's post-measurement state of Eq. (13) is $\rho^B_{a|x}=\operatorname{Tr}_A[(A_{a|x}\otimes\mathbb 1)\rho_{AB}]/p(a|x)$; when $p(a|x)=0$ the conditional operator is $0$ and Eq. (13) is undefined.
--
--   **Formalization Note** The operator is kept unnormalized; antidistinguishability is unchanged by positive rescaling, and a zero operator is annihilated by every measurement element.
-- source:
--   Renner, Lobo, Konderak, Augusiak, Acín, arXiv:2604.26605v1, Sec. III, Eq. (13), p. 4

import Mathlib
import Definitions.hex_81.hex_76.Def_FullNonlocality_QuantumBehaviour

set_option autoImplicit false

open Matrix
open scoped Kronecker

/-!
Bob's post-measurement operators (Renner, Lobo, Konderak, Augusiak, Acín, arXiv:2604.26605v1,
Sec. III, Eq. (13), p. 4).
-/

namespace FullNonlocality

/-- Bob's unnormalized conditional operator `Tr_A[(E ⊗ 1) ρ_AB]` for an element `E` of Alice's
measurement: the partial trace over Alice's system, with entries
`∑_a ((E ⊗ 1) ρ)_{(a, b), (a, b')}`. When `p(a|x) = Tr[(E ⊗ 1) ρ] > 0` it is `p(a|x)` times
Bob's post-measurement state `ρ^B_{a|x}` of Eq. (13); when `p(a|x) = 0` it is `0`. -/
def condOp {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιB]
    (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ) (E : Matrix ιA ιA ℂ) : Matrix ιB ιB ℂ :=
  fun b b' => ∑ a, ((E ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρ) (a, b) (a, b')

end FullNonlocality


