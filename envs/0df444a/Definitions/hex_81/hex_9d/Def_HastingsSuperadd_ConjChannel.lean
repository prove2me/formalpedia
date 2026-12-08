-- Prove2me | Definitions.hex_81.hex_9d.Def_HastingsSuperadd_ConjChannel
-- name    : HastingsSuperadd_ConjChannel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:07.944411+00:00
-- url     : https://prove2.me/theorems/819db70c-5a14-5b94-a633-2a748180b06e
-- title:
--   The conjugate channel $E^C(\rho)=\sum_{i,j}\frac{l_il_j}{L^2}\operatorname{Tr}(U_i^\dagger\rho U_j)|i\rangle\langle j|$
-- statement:
--   For amplitudes $l_1,\dots,l_D$ with $L^2=\sum_kl_k^2$ and $N\times N$ unitaries $U_1,\dots,U_D$, the conjugate channel maps $N\times N$ matrices to $D\times D$ matrices by
--   $$E^C(\rho)=\sum_{i=1}^D\sum_{j=1}^D\frac{l_il_j}{L^2}\operatorname{Tr}\big(U_i^\dagger\rho\,U_j\big)\,|i\rangle\langle j| .$$
--   It is the complementary channel of $E$ for the Kraus operators $(l_i/L)U_i^\dagger$.
--
--   **Formalization Note** Both indices run over $\mathrm{Fin}\,D$.
-- source:
--   M. B. Hastings, Superadditivity of communication capacity using entangled inputs, arXiv:0809.3972v4, p. 4, Eq. (19)

import Mathlib

/-!
# The conjugate channel `E^C`

Hastings, *Superadditivity of communication capacity using entangled inputs*, arXiv:0809.3972v4,
p. 4, Eq. (19) (PDF p. 4).

`conjChannel l U ρ = E^C(ρ) = ∑ᵢ ∑ⱼ (lᵢ lⱼ/L²) Tr(Uᵢ† ρ Uⱼ) |i⟩⟨j|`, `L² = ∑ₖ lₖ²`, a map from
`N × N` matrices to `D × D` matrices indexed by `Fin D` (the paper's `i, j = 1, …, D`).
-/

noncomputable section

namespace HastingsSuperadd

/-- The conjugate channel `E^C(ρ) = ∑ᵢ ∑ⱼ (lᵢ lⱼ/L²) Tr(Uᵢ† ρ Uⱼ) |i⟩⟨j|` from `N × N` to `D × D`
matrices (Eq. (19), arXiv:0809.3972v4, p. 4), `L² = ∑ₖ lₖ²`: the complementary channel of `E` for the
Kraus family `(lᵢ/L) Uᵢ†`. -/
def conjChannel {N D : ℕ} (l : Fin D → ℝ) (U : Fin D → Matrix.unitaryGroup (Fin N) ℂ)
    (ρ : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  fun i j => ((l i * l j / ∑ k, l k ^ 2 : ℝ) : ℂ) *
    Matrix.trace (star (U i : Matrix (Fin N) (Fin N) ℂ) * ρ * (U j : Matrix (Fin N) (Fin N) ℂ))

end HastingsSuperadd


