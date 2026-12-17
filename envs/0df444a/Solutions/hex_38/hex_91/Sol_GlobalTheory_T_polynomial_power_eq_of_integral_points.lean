-- Prove2me | solution 1 for GlobalTheory.T.polynomial_power_eq_of_integral_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:51:32.046261+00:00
-- url     : https://prove2.me/submissions/4009ebd6-58d6-4111-98c3-242676737321

import Mathlib
import Definitions.hex_a8.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialPowerEqOfIntegralPoints
import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_18.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MumfordUShimOf
import Definitions.hex_92.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialPowerEqOfIntegralPointsStatement
import Theorems.hex_33.hex_96.Thm_GlobalTheory_linForm_pow_ext_of_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {ι : Type} [Fintype ι] (n : ℕ) (Λ₁ Λ₂ : MvPolynomial ι ℝ →ₗ[ℝ] ℝ), (∀ a : ι → ℤ, Λ₁ ((∑ x, MvPolynomial.C (a x : ℝ) * MvPolynomial.X x) ^ n) = Λ₂ ((∑ x, MvPolynomial.C (a x : ℝ) * MvPolynomial.X x) ^ n)) → ∀ t : ι → ℝ, Λ₁ ((∑ x, MvPolynomial.C (t x) * MvPolynomial.X x) ^ n) = Λ₂ ((∑ x, MvPolynomial.C (t x) * MvPolynomial.X x) ^ n) := by
  first | exact @GlobalTheory.linForm_pow_ext_of_int | exact GlobalTheory.linForm_pow_ext_of_int | (intros; apply GlobalTheory.linForm_pow_ext_of_int <;> assumption)
end _root_.GlobalTheory.T
