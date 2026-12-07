-- Prove2me | solution 1 for Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2.sqrt_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:14:09.160278+00:00
-- url     : https://prove2.me/submissions/2dcf5959-ba12-4093-aa49-a6518f7cdc0e

import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_35.hex_b9.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SumIccTelescope
import Definitions.hex_2e.hex_d7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_IndicatorIntegersEq
import Definitions.hex_83.hex_2a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SqrtHalf
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel NNReal
open Ad3 Ad3.SchwartzSpaceL2 Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2
namespace Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2
theorem _root_.solution (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℤ) :
    ((((residueCard F : ℝ≥0) ^ (-n) : ℝ≥0) : ℝ) : ℂ) ^ (1 / 2 : ℂ) = Spherical.sqrtQ F ^ (-n) := by
  set s := NNReal.sqrt (residueCard F : ℝ≥0) with hs
  have hs2 : (residueCard F : ℝ≥0) = s ^ 2 := (NNReal.sq_sqrt _).symm
  have hpow : ((residueCard F : ℝ≥0)) ^ (-n) = (s ^ (-n)) ^ 2 := by
    rw [hs2, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_natCast, ← _root_.zpow_mul, mul_comm]
  have key : ∀ r : ℝ, 0 ≤ r → ((r ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (r : ℂ) := by
    intro r hr
    have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, ← Complex.ofReal_cpow (sq_nonneg r), ← Real.sqrt_eq_rpow, Real.sqrt_sq hr]
  rw [hpow, NNReal.coe_pow, key _ (NNReal.coe_nonneg _), NNReal.coe_zpow, Complex.ofReal_zpow]
  rfl
end Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2
