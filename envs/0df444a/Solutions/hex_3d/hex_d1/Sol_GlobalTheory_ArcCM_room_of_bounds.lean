-- Prove2me | solution 1 for GlobalTheory.ArcCM.room_of_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:50:24.754555+00:00
-- url     : https://prove2.me/submissions/dfe7160e-615b-44c2-9f94-a03c3111241e

import Mathlib
import Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CarchAt
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_b9.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_QatOfBridgeAlt
import Definitions.hex_59.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_FinitePlaceArcs_BeSumPf
import Definitions.hex_f5.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecConj
import Definitions.hex_f6.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_QbridgeOfNumGood
import Definitions.hex_80.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmFamilyFunctionalsDetectLowCoefficients
import Definitions.hex_44.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmArcDatumFamilyFunctionalBoundedLinearOnCuspForStatement
import Definitions.hex_77.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_QuotientBoundOfKillDetectConstantRoom
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.Pj.QAt Formalism.MainNotions Formalism.BasicNotions Formalism.L2.LamCM GlobalTheory.ArcCM
open GlobalTheory GlobalTheory.ArcCM
namespace GlobalTheory.ArcCM
theorem _root_.solution {z k Ch Ah C₀ A₀ Cd Ad Carch Bdeg lρ beSum : ℝ} (hz : 1 ≤ z) (hk : 0 ≤ k) (hCh : 0 ≤ Ch)
    (hC₀ : 0 ≤ C₀) (hCd : 0 ≤ Cd) (h1 : Carch ≤ C₀ * z ^ A₀ * k) (h2 : Bdeg ≤ C₀ * z ^ A₀ * k)
    (h3 : lρ ≤ Cd * z ^ Ad * k) (h4 : beSum ≤ C₀ * z ^ A₀ * k) :
    Ch * z ^ Ah * k + Carch + Bdeg + lρ / 2 ≤ (Ch + 3 * C₀ + Cd) * z ^ (max Ah (max A₀ Ad)) * k ∧
      beSum ≤ (Ch + 3 * C₀ + Cd) * z ^ (max Ah (max A₀ Ad)) * k := by
  set Ac := max Ah (max A₀ Ad)
  have hmono : ∀ A, A ≤ Ac → z ^ A ≤ z ^ Ac := fun A hA => Real.rpow_le_rpow_of_exponent_le hz hA
  have hAh : z ^ Ah ≤ z ^ Ac := hmono _ (le_max_left _ _)
  have hA₀ : z ^ A₀ ≤ z ^ Ac := hmono _ (le_trans (le_max_left _ _) (le_max_right _ _))
  have hAd : z ^ Ad ≤ z ^ Ac := hmono _ (le_trans (le_max_right _ _) (le_max_right _ _))
  have hzA : 0 ≤ z ^ Ac := Real.rpow_nonneg (by linarith) _
  have e0 : Ch * z ^ Ah * k ≤ Ch * z ^ Ac * k :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAh hCh) hk
  have e1 : C₀ * z ^ A₀ * k ≤ C₀ * z ^ Ac * k :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA₀ hC₀) hk
  have e2 : Cd * z ^ Ad * k ≤ Cd * z ^ Ac * k :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAd hCd) hk
  have p0 : 0 ≤ Ch * z ^ Ac * k := mul_nonneg (mul_nonneg hCh hzA) hk
  have p1 : 0 ≤ C₀ * z ^ Ac * k := mul_nonneg (mul_nonneg hC₀ hzA) hk
  have p2 : 0 ≤ Cd * z ^ Ac * k := mul_nonneg (mul_nonneg hCd hzA) hk
  have e : (Ch + 3 * C₀ + Cd) * z ^ Ac * k = Ch * z ^ Ac * k + 3 * (C₀ * z ^ Ac * k) + Cd * z ^ Ac * k := by ring
  rw [e]
  constructor <;> linarith
end GlobalTheory.ArcCM
