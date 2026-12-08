-- Prove2me | Definitions.hex_e9.hex_df.Def_HastingsSuperadd_deltaSmax
-- name    : HastingsSuperadd_deltaSmax
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:08.716239+00:00
-- url     : https://prove2.me/theorems/e9df1b4d-edd2-54c3-8d31-c212306f2d79
-- title:
--   The entropy deficit $\delta S^{\max}=c_1/D+p_1(D)\sqrt{\ln N/N}$
-- statement:
--   For a real constant $c_1$ and a real polynomial $p_1$,
--   $$\delta S^{\max}=\frac{c_1}{D}+p_1(D)\sqrt{\frac{\ln N}{N}} .$$
--   The paper writes $\delta S^{\max}=c_1/D+p_1(D)\,O(\sqrt{\ln(N)/N})$ with $p_1(D)=\mathrm{poly}(D)$. The constant hidden in the $O(\cdot)$ is absorbed into $p_1$, which Lemma 5 chooses.
-- source:
--   M. B. Hastings, Superadditivity of communication capacity using entangled inputs, arXiv:0809.3972v4, p. 2, Eq. (11); p. 4, Eq. (22)

import Mathlib

/-!
# The entropy deficit `δS^max`

Hastings, *Superadditivity of communication capacity using entangled inputs*, arXiv:0809.3972v4,
p. 2, Eq. (11) and p. 4, Eq. (22) (PDF pp. 2, 4):
`δS^max = c₁/D + p₁(D) O(√(ln N / N))`, `c₁` a constant and `p₁(D) = poly(D)`.

`deltaSmax c₁ p₁ D N = c₁/D + p₁(D) √(ln N / N)`, with the constant of the `O(·)` absorbed into the
real polynomial `p₁`; `c₁` and `p₁` are the parameters that Lemma 5 chooses.
-/

noncomputable section

namespace HastingsSuperadd

/-- `δS^max = c₁/D + p₁(D) √(ln N / N)` (Eqs. (11), (22), arXiv:0809.3972v4, pp. 2, 4), for a
constant `c₁` and a real polynomial `p₁` evaluated at `D`; the `O(·)` constant of the printed
`p₁(D) O(√(ln N/N))` is absorbed into `p₁`. -/
def deltaSmax (c₁ : ℝ) (p₁ : Polynomial ℝ) (D N : ℕ) : ℝ :=
  c₁ / D + p₁.eval (D : ℝ) * Real.sqrt (Real.log N / N)

end HastingsSuperadd


