-- Prove2me | Definitions.hex_87.hex_2f.Def_FullNonlocality_MUBPostMeas
-- name    : FullNonlocality_MUBPostMeas
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:35.711501+00:00
-- url     : https://prove2.me/theorems/872f29ee-9803-568d-a2e0-9056fe427ae5
-- title:
--   Bob's post-measurement vectors (D2) for MUB measurements and the overlap function $f(\lambda)$ (App. D-E, pp. 12-13)
-- statement:
--   Let Alice measure $|\psi\rangle_{AB}=\sum_{i<d}\sqrt{\lambda_i}|ii\rangle$ along bases $\{|A_{a|x}\rangle\}_a$, $x\in[n]$, the first of which is the Schmidt basis, $|A_{a|1}\rangle=|a\rangle$, and the others are written as $|A_{a|x}\rangle=\frac1{\sqrt d}\sum_j e^{i\phi^j_{a|x}}|j\rangle$ (Eq. (D1)). Bob's post-measurement vectors are (Eq. (D2))
--   $$|\psi^B_{a|x}\rangle=\begin{cases}|a\rangle & x=1,\\ \sum_{j}\sqrt{\lambda_j}\,e^{-i\phi^j_{a|x}}|j\rangle & x\ne1,\end{cases}\qquad e^{-i\phi^j_{a|x}}=\sqrt d\,\overline{\langle j|A_{a|x}\rangle}.$$
--   The overlap function is $f(\lambda)=\sum_j|\lambda_j-\lambda|+\lambda\sqrt d$ (Eqs. (D3), (E1)).
--
--   **Formalization Note** The first setting $x=1$ is index $0$. The phases are not separate data: for $x\ne1$ the vector is defined from the basis vectors by $e^{-i\phi^j_{a|x}}=\sqrt d\,\overline{\langle j|A_{a|x}\rangle}$ (p. 13), which agrees with (D2) whenever $|\langle j|A_{a|x}\rangle|=1/\sqrt d$, in particular for bases unbiased to the Schmidt basis.
-- source:
--   Renner, Lobo, Konderak, Augusiak, Acín, arXiv:2604.26605v1, App. D, Eqs. (D1)-(D3), p. 12; App. E, Eq. (E1), p. 13

import Mathlib

set_option autoImplicit false

/-!
Bob's post-measurement vectors for MUB measurements on a Schmidt-form state and the overlap
function `f` (Renner, Lobo, Konderak, Augusiak, Acín, arXiv:2604.26605v1, App. D, Eqs. (D1)-(D3),
pp. 12-13; App. E, Eq. (E1), p. 13).
-/

namespace FullNonlocality

/-- Bob's post-measurement vectors of Eq. (D2) (arXiv:2604.26605v1, App. D, p. 12) when Alice
measures `∑_i √λ_i |ii⟩` along the bases `e`: `|a⟩` for the first basis (index `0`, the Schmidt
basis), and `∑_j √λ_j e^{−iφ^j_{a|x}} |j⟩` otherwise, where `e^{−iφ^j_{a|x}} = √d · conj ⟨j|A_{a|x}⟩`
(p. 13). -/
noncomputable def postMeasVecD {n d : ℕ} (lam : Fin d → ℝ) (e : Fin n → Fin d → Fin d → ℂ)
    (x : Fin n) (a : Fin d) : Fin d → ℂ :=
  if x.val = 0 then Pi.single a 1
  else fun j => (Real.sqrt (lam j) : ℂ) * (Real.sqrt d : ℂ) * star (e x a j)

/-- The function `f(λ) = ∑_j |λ_j − λ| + λ √d` of Eqs. (D3), (E1). -/
noncomputable def overlapFun {d : ℕ} (lam : Fin d → ℝ) (t : ℝ) : ℝ :=
  ∑ j, |lam j - t| + t * Real.sqrt d

end FullNonlocality


