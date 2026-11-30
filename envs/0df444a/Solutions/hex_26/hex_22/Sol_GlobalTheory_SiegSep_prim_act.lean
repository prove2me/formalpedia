-- Prove2me | solution 1 for GlobalTheory.SiegSep.prim_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:16:13.693132+00:00
-- url     : https://prove2.me/submissions/0568faa2-3ca5-4ba2-aad4-10a2db634f2b

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerSlActionRowVectorStatement
import Definitions.hex_ce.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficientsStatement
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral
import Definitions.hex_bd.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitIndexAddIntVector
import Definitions.hex_23.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdmissibleOfSl2Action
import Definitions.hex_f4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelInvarianceImpliesCongruence

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.SiegSep
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.SiegQ
namespace GlobalTheory.SiegSep
theorem _root_.solution {M : ℕ} {a b : ℤ} (hab : ¬ ((M : ℤ) ∣ a ∧ (M : ℤ) ∣ b)) (δ : SL(2, ℤ)) :
    ¬ ((M : ℤ) ∣ (a * en δ 0 0 + b * en δ 1 0) ∧ (M : ℤ) ∣ (a * en δ 0 1 + b * en δ 1 1)) := by
  rintro ⟨h1, h2⟩
  have hd : en δ 0 0 * en δ 1 1 - en δ 0 1 * en δ 1 0 = 1 := by
    have := δ.det_coe; rw [Matrix.det_fin_two] at this; simpa [en] using this
  apply hab
  constructor
  · have e : a = (a * en δ 0 0 + b * en δ 1 0) * en δ 1 1 - (a * en δ 0 1 + b * en δ 1 1) * en δ 1 0 := by
      linear_combination (-a) * hd
    rw [e]; exact dvd_sub (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
  · have e : b = (a * en δ 0 1 + b * en δ 1 1) * en δ 0 0 - (a * en δ 0 0 + b * en δ 1 0) * en δ 0 1 := by
      linear_combination (-b) * hd
    rw [e]; exact dvd_sub (dvd_mul_of_dvd_left h2 _) (dvd_mul_of_dvd_left h1 _)
end GlobalTheory.SiegSep
