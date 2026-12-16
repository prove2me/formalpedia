-- Prove2me | Definitions.hex_2a.hex_b0.Def_Chemotaxis_Paper2_IntervalDomainFluxIntegrandDeriv
-- name    : Chemotaxis_Paper2_IntervalDomainFluxIntegrandDeriv
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:53:28.610364+00:00
-- url     : https://prove2.me/theorems/2ab0082b-f48a-5476-a9e2-f33e1ea1a559
-- title:
--   Pointwise derivative of the chemotactic flux factor
-- statement:
--   Let $V$ be a real-valued profile on $\mathbb R$ and let $\beta\in\mathbb R$. Suppose $V$ has derivative $v_x$ at $x$, its derivative has derivative $v_{xx}$ at $x$, and $1+V(x)>0$. Then the flux factor has derivative
--   $$
--   \left.\frac{d}{dy}\left[V'(y)(1+V(y))^{-\beta}\right]\right|_{y=x}
--   =-\beta(1+V(x))^{-\beta-1}v_x^2+(1+V(x))^{-\beta}v_{xx}.
--   $$
--
--   The identity separates the contribution from the concentration-dependent sensitivity from the contribution from the second spatial derivative.
-- source:
--   Chemotaxis/Paper2/IntervalDomainFluxIntegrandDeriv.lean, lines 22-43, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

set_option maxSynthPendingDepth 3

section
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
/-- **Flux-integrand derivative (multiplicative form).**  For a profile `V`
with `HasDerivAt V vx x` and `HasDerivAt (deriv V) vxx x` and `1 + V x > 0`,
the flux integrand `y ↦ deriv V y · (1 + V y)^{−β}` has derivative
`−β·(1+V x)^{−β−1}·vx² + (1+V x)^{−β}·vxx` at `x`. -/
theorem flux_integrand_hasDerivAt
    {V : ℝ → ℝ} {β vx vxx x : ℝ}
    (hV : HasDerivAt V vx x)
    (hVxx : HasDerivAt (deriv V) vxx x)
    (hpos : 0 < 1 + V x) :
    HasDerivAt (fun y => deriv V y * (1 + V y) ^ (-β))
      (-β * (1 + V x) ^ (-β - 1) * vx ^ 2 + (1 + V x) ^ (-β) * vxx) x := by
  -- Derivative of the denominator factor `(1+V)^{−β}` via the rpow chain rule.
  have hbase : HasDerivAt (fun y => 1 + V y) vx x := hV.const_add 1
  have hφ : HasDerivAt (fun y => (1 + V y) ^ (-β))
      (vx * (-β) * (1 + V x) ^ (-β - 1)) x :=
    hbase.rpow_const (Or.inl (ne_of_gt hpos))
  -- Product rule with the numerator `deriv V` (derivative `vxx`, value `vx`).
  have hmul := hVxx.mul hφ
  rw [hV.deriv] at hmul
  -- Reconcile the two derivative expressions.
  convert hmul using 1 <;> (try rfl)
  ring
end Chemotaxis.MinPersistenceAtoms
end
end


