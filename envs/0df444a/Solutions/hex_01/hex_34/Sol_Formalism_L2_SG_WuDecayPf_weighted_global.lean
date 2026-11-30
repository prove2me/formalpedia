-- Prove2me | solution 1 for Formalism.L2.SG.WuDecayPf.weighted_global
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:04:50.584977+00:00
-- url     : https://prove2.me/submissions/853fb5ae-0a61-40aa-acfc-1f8a14fc4594

import Mathlib
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Theorems.hex_a2.hex_5f.Thm_Formalism_L2_SG_WuDecayPf_weight_exponent_nonneg
import Theorems.hex_dc.hex_ac.Thm_Formalism_L2_SG_WuDecayPf_normInf_nonneg
import Theorems.hex_b1.hex_e9.Thm_Formalism_L2_SG_WuDecayPf_normInf_mul_le
import Theorems.hex_ad.hex_aa.Thm_Formalism_L2_SG_WuDecayPf_integrable_gW
import Theorems.hex_2b.hex_11.Thm_Formalism_L2_SG_WuDecayPf_F_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.WuDecayPf
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.WuDecayPf
theorem _root_.solution (hC : CoefWeighted X) (x0 : X.B.I.Ginf) :
    ∫⁻ y, ‖mX X (x0⁻¹ * y)‖ₑ * ENNReal.ofReal (normInf X y ^ N1 X) ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) < ⊤ := by
  set F : X.B.I.Ginf → ℝ≥0∞ := fun y => ‖mX X y‖ₑ * ENNReal.ofReal (normInf X y ^ N1 X) with hF
  set c : ℝ≥0∞ := ENNReal.ofReal (normInf X x0 ^ N1 X) with hc
  have hle : ∀ y, ‖mX X (x0⁻¹ * y)‖ₑ * ENNReal.ofReal (normInf X y ^ N1 X) ≤ c * F (x0⁻¹ * y) := by
    intro y
    have h1 : normInf X y ≤ normInf X x0 * normInf X (x0⁻¹ * y) := by
      have := normInf_mul_le X x0 (x0⁻¹ * y)
      rwa [mul_inv_cancel_left] at this
    have h2 : normInf X y ^ N1 X ≤ normInf X x0 ^ N1 X * normInf X (x0⁻¹ * y) ^ N1 X := by
      rw [← Real.mul_rpow (normInf_nonneg X _) (normInf_nonneg X _)]
      exact Real.rpow_le_rpow (normInf_nonneg X _) h1 (weight_exponent_nonneg X)
    have h3 : ENNReal.ofReal (normInf X y ^ N1 X) ≤
        c * ENNReal.ofReal (normInf X (x0⁻¹ * y) ^ N1 X) := by
      rw [hc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (normInf_nonneg X _) _)]
      exact ENNReal.ofReal_le_ofReal h2
    calc ‖mX X (x0⁻¹ * y)‖ₑ * ENNReal.ofReal (normInf X y ^ N1 X)
        ≤ ‖mX X (x0⁻¹ * y)‖ₑ * (c * ENNReal.ofReal (normInf X (x0⁻¹ * y) ^ N1 X)) := by gcongr
      _ = c * F (x0⁻¹ * y) := by rw [hF]; ring
  have hFin : ∫⁻ y, F y ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) < ⊤ := by
    have hI : Integrable (fun y : X.B.I.Ginf => ∏ v, gW X v (y v)) (Formalism.L2.SG.ProjRows.muInf X.B.I) :=
      Integrable.fintype_prod_dep (fun v => integrable_gW X hC v)
    have := hI.2
    unfold HasFiniteIntegral at this
    refine lt_of_eq_of_lt (lintegral_congr fun y => ?_) this
    exact F_eq X y
  calc ∫⁻ y, ‖mX X (x0⁻¹ * y)‖ₑ * ENNReal.ofReal (normInf X y ^ N1 X) ∂(Formalism.L2.SG.ProjRows.muInf X.B.I)
      ≤ ∫⁻ y, c * F (x0⁻¹ * y) ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) := lintegral_mono hle
    _ = c * ∫⁻ y, F (x0⁻¹ * y) ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = c * ∫⁻ y, F y ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) := by
        rw [lintegral_mul_left_eq_self F x0⁻¹]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFin
end Formalism.L2.SG.WuDecayPf
