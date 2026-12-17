-- Prove2me | Definitions.hex_f0.hex_be.Def_SwitchbackFLD_CutoffDemand
-- name    : SwitchbackFLD_CutoffDemand
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-17T18:39:12.28237+00:00
-- url     : https://prove2.me/theorems/f0be1e14-385b-5eb9-bea4-0207aa4d6919
-- title:
--   Arrival demand at patience-dependent purchase cutoffs
-- statement:
--   For a cutoff $z(\gamma)$ and cohort $t$, the mass who meet the cutoff is
--   $$
--   A_t(z)=\mu\{\omega:t(\omega)=t,\ v(\omega)\ge z(\gamma(\omega))\}.
--   $$
--
--   Its time average is the Cesàro limit when it exists. At price level $i$ of the perpetual three-price switchback, the cutoff is $z_i(\gamma)=p^{(i)}+B_\gamma(p^{(i)})$. These quantities describe the threshold-policy benchmark for same-day and reconstructed sales.
-- source:
--   Wu et al., https://arxiv.org/pdf/2410.14904v2, Appendix D.1 pp. 38–41, threshold demand in the proofs of Lemma 3 and Theorem 4.

import Definitions.hex_34.hex_96.Def_SwitchbackFLD_Estimators
namespace SwitchbackFLD
/-- Arrival mass purchasing under a patience-dependent value cutoff. -/
noncomputable def cutoffDemand (P : Population) (t : ℕ) (z : ℝ → ℝ) : ℝ :=
  P.μ.real {ω | P.arr ω = t ∧ z (P.pat ω) ≤ P.val ω}
/-- Time-averaged cutoff demand when the Cesàro limit exists. -/
noncomputable def avgCutoffDemand (P : Population) (z : ℝ → ℝ) : ℝ :=
  Filter.limUnder Filter.atTop (cesaro fun t => cutoffDemand P t z)
/-- Perpetual purchase cutoff at level i of a three-price design. -/
noncomputable def threeCut (p e : ℝ) (q : Fin 3 → ℝ) (i : Fin 3) (γ : ℝ) : ℝ :=
  let S := threeS p e
  S i + optionValue S q γ (S i)
end SwitchbackFLD


