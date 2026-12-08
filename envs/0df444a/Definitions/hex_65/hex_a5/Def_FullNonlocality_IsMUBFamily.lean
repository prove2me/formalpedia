-- Prove2me | Definitions.hex_65.hex_a5.Def_FullNonlocality_IsMUBFamily
-- name    : FullNonlocality_IsMUBFamily
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:35.016539+00:00
-- url     : https://prove2.me/theorems/65a55fd4-c160-5b29-8d37-2c3617a17746
-- title:
--   Families of $n$ mutually unbiased bases of $\mathbb C^d$ (Sec. V, Eq. (21), p. 5)
-- statement:
--   A family $e_x=(e_{x,0},\dots,e_{x,d-1})$, $x\in[n]$, of vectors of $\mathbb C^d$ is a family of $n$ **mutually unbiased bases** if every $e_x$ is an orthonormal basis, $\langle e_{x,a}|e_{x,a'}\rangle=\delta_{aa'}$, and vectors of two different bases satisfy $|\langle e_{x,a}|e_{x',a'}\rangle|^2=1/d$ for $x\ne x'$, i.e. $|\langle A_{a|x}|A_{a'|x'}\rangle|=1/\sqrt d$ (Eq. (21)). "There are at least $n$ MUBs in dimension $d$" means that such a family exists.
--
--   **Formalization Note** Vectors are coordinate functions `Fin d → ℂ` with $\langle u|v\rangle=\sum_j\overline{u_j}v_j$. This is the same condition as `DesignTest.IsMUBFamily` (orthonormal bases with $|\langle\cdot|\cdot\rangle|^2=1/d$ across bases), which is not yet published (status public_requested), so it is restated here without its unit-vector subtype.
-- source:
--   Renner, Lobo, Konderak, Augusiak, Acín, arXiv:2604.26605v1, Sec. V, Eq. (21), p. 5

import Mathlib

set_option autoImplicit false

open Matrix

/-!
Mutually unbiased bases (Renner, Lobo, Konderak, Augusiak, Acín, arXiv:2604.26605v1, Sec. V,
Eq. (21), p. 5).
-/

namespace FullNonlocality

/-- `n` mutually unbiased bases of `ℂ^d` (Eq. (21), p. 5): every `e x = (e x 0, …, e x (d−1))` is an
orthonormal basis (`⟨e x a | e x a'⟩ = δ_{a a'}`, vectors as coordinate functions
`Fin d → ℂ`, inner product `∑_j conj (u j) * v j`), and vectors of two different bases satisfy
`|⟨e x a | e x' a'⟩|² = 1/d`, i.e. `|⟨A_{a|x}|A_{a'|x'}⟩| = 1/√d`. -/
def IsMUBFamily {n d : ℕ} (e : Fin n → Fin d → Fin d → ℂ) : Prop :=
  (∀ x a a', star (e x a) ⬝ᵥ e x a' = if a = a' then 1 else 0) ∧
    ∀ x x', x ≠ x' → ∀ a a', ‖star (e x a) ⬝ᵥ e x' a'‖ ^ 2 = 1 / (d : ℝ)

end FullNonlocality


