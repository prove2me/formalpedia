-- Prove2me | Definitions.hex_66.hex_b2.Def_ScreeningTollsDamages_Assumption1
-- name    : ScreeningTollsDamages_Assumption1
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:06.451064+00:00
-- url     : https://prove2.me/theorems/66b28810-24ce-5de5-a4d2-861740ef9879
-- title:
--   Assumption 1: strictly positive Lipschitz density $f$ on $[0,1]^2$; the joint c.d.f.
-- statement:
--   The distribution with density $f$ on $[0,L]^2$. **Assumption 1**: $F$ has a strictly positive, Lipschitz continuous density $f$ on $[0,1]^2$ (integrating to $1$). The joint c.d.f. is $F(a,b) = F([0,a] \times [0,b])$.
-- source:
--   Filip Tokarski, Screening with Tolls and Damages, arXiv:2508.04456v6, Assumption 1, p. 14

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism

open MeasureTheory

namespace ScreeningTollsDamages

/-- The distribution on the square `[0, L]²` with density `f`:
`F(E) = ∫_{E ∩ [0, L]²} f(a, b) d(a, b)`. -/
noncomputable def densityMeasure (L : ℝ) (f : ℝ → ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (typeSquare L)).withDensity (fun p => ENNReal.ofReal (f p.1 p.2))

/-- **Assumption 1** (arXiv:2508.04456v6, p. 14): `F` has a strictly positive, Lipschitz
continuous density `f` on `[0, 1]²` (`f` integrates to one there, so `densityMeasure 1 f` is a
probability distribution). -/
def Assumption1 (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ p ∈ typeSquare 1, 0 < f p.1 p.2) ∧
    (∃ K : NNReal, LipschitzOnWith K (fun p : ℝ × ℝ => f p.1 p.2) (typeSquare 1)) ∧
    ∫ p in typeSquare 1, f p.1 p.2 = 1

/-- The joint c.d.f. `F(a, b) = F([0, a] × [0, b])` of a type distribution `μ` on `[0, 1]²`. -/
noncomputable def cdf (μ : Measure (ℝ × ℝ)) (a b : ℝ) : ℝ :=
  (μ (Set.Iic a ×ˢ Set.Iic b)).toReal

end ScreeningTollsDamages


