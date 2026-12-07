-- Prove2me | solution 2 for GlobalTheory.SpecialSmall.ev_pow_le_exp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T03:44:57.525363+00:00
-- url     : https://prove2.me/submissions/c77f2f74-0472-4f8c-af0a-23d84ffc5400

import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_32.hex_ef.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallFacts
import Definitions.hex_e5.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JointConditionTameBound
import Definitions.hex_80.hex_ca.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrysOnCond
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_6a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpecialPrimesSmallAlongFamily
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_32.hex_f8.Thm_Formalism_MainNotions_Lnk_ev_pow_le_exp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
noncomputable section
open GlobalTheory GlobalTheory.SpecialSmall
open Filter Real
theorem solution {eps : ℝ} (he : 0 < eps) (K s : ℝ) :
    ∀ᶠ x : ℝ in atTop, K * x ^ s ≤ Real.exp (x ^ eps) := by 
  have hlim := (isLittleO_rpow_exp_atTop (s / eps)).comp_tendsto (tendsto_rpow_atTop he)
  have h1 : ∀ᶠ x : ℝ in Filter.atTop, ‖x ^ s‖ ≤ (1 / (|K| + 1)) * ‖Real.exp (x ^ eps)‖ := by
    have h0 := hlim.bound (show (0 : ℝ) < 1 / (|K| + 1) by positivity)
    filter_upwards [h0, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hpow : (x ^ eps) ^ (s / eps) = x ^ s := by
      rw [← Real.rpow_mul (by linarith), mul_div_cancel₀ s he.ne']
    simpa [Function.comp, hpow] using hx
  filter_upwards [h1, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hxs : 0 ≤ x ^ s := Real.rpow_nonneg (by linarith) s
  have hexp : 0 ≤ Real.exp (x ^ eps) := (Real.exp_pos _).le
  rw [Real.norm_of_nonneg hxs, Real.norm_of_nonneg hexp] at hx
  have hK : K ≤ |K| + 1 := by linarith [le_abs_self K]
  calc K * x ^ s ≤ (|K| + 1) * x ^ s := mul_le_mul_of_nonneg_right hK hxs
    _ ≤ (|K| + 1) * ((1 / (|K| + 1)) * Real.exp (x ^ eps)) := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = Real.exp (x ^ eps) := by field_simp
