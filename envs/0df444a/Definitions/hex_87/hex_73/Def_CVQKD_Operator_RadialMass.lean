-- Prove2me | Definitions.hex_87.hex_73.Def_CVQKD_Operator_RadialMass
-- name    : CVQKD_Operator_RadialMass
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:51.935342+00:00
-- url     : https://prove2.me/theorems/8773c25b-ae4b-50b9-91d2-22384bea4ebb
-- title:
--   CVQKD definitions for Operator / RadialMass
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Operator.RadialMass` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `integrableOn_radialMoment`, `radialDensity_eq_moments`, `radialDensity_nonneg`, `radialMomentPrimitive` (4 declarations in total).
--
--   Mathematically, these definitions belong to the truncated coherent-mixture operators, domains, and finite-dimensional pair-sector compressions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Operator.RadialMass` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Operator/RadialMass.lean#L11-L123

import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_85.hex_25.Def_CVQKD_Resolution_MatrixBallMass

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace CVQKD.Operator

def radialMomentPrimitive (j : Fin 3) (x : ℝ) : ℝ :=
  ![(1-x)⁻¹^3/3, (3*x-1)/(6*(1-x)^3), x^3/(3*(1-x)^3)] j

theorem integrableOn_radialMoment {η : ℝ} (hη1 : η < 1) (j : ℕ) :
    IntegrableOn (fun x : ℝ => x^j/(1-x)^4) (Ioo 0 η) := by
  have hc : ContinuousOn (fun x : ℝ => x^j/(1-x)^4) (Icc 0 η) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    apply pow_ne_zero
    linarith [hx.2]
  exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self

theorem radialDensity_eq_moments (n : ℕ) (x y : ℝ) :
    Gaussian.radialDensity n x y = Gaussian.aN n / 2 *
      ((x^2/(1-x)^4)*(y^0/(1-y)^4) + (x^0/(1-x)^4)*(y^2/(1-y)^4) -
        2*((x^1/(1-x)^4)*(y^1/(1-y)^4))) := by
  simp only [Gaussian.radialDensity, div_eq_mul_inv, mul_inv_rev, pow_zero, pow_one]
  ring

theorem radialDensity_nonneg {n : ℕ} (hn : 4 ≤ n) (x y : ℝ) :
    0 ≤ Gaussian.radialDensity n x y := by
  have ha := Gaussian.aN_nonneg hn
  unfold Gaussian.radialDensity
  positivity

end CVQKD.Operator


