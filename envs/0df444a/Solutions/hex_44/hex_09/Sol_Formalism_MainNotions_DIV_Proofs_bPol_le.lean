-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.bPol_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T08:46:49.341875+00:00
-- url     : https://prove2.me/submissions/703e7253-b703-4bb9-a768-cbbe3c65b4d8

import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Theorems.hex_54.hex_16.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_sc_x_pos
import Theorems.hex_8f.hex_0f.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_szPol
import Theorems.hex_2f.hex_bf.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_b
import Theorems.hex_9a.hex_00.Thm_Formalism_MainNotions_DIV_Proofs_szPol_le_rpow
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.HHParts
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} (L : SizeData₂ D)
variable {L}
namespace Formalism.MainNotions.DIV.Proofs.HHParts
namespace _root_.Formalism.MainNotions.DIV.Proofs
theorem _root_.solution (hS : SizesAt L) (C : ℝ) (e : ℕ) (hx : max 9 C ≤ L.sc.x) :
    C * szPol L ^ e * L.sc.b ≤ L.sc.x ^ ((e : ℝ) * (max L.Ct 5 + 3) + 1) * L.sc.b := by
  have hx0 : 0 < L.sc.x := sc_x_pos L
  have hx9 : 9 ≤ L.sc.x := (le_max_left _ _).trans hx
  have hxC : C ≤ L.sc.x := (le_max_right _ _).trans hx
  have hp := szPol_le_rpow hS hx9
  have hP := one_le_szPol L
  have hb := one_le_b L
  have h1 : szPol L ^ e ≤ L.sc.x ^ ((e : ℝ) * (max L.Ct 5 + 3)) := by
    calc szPol L ^ e ≤ (L.sc.x ^ (max L.Ct 5 + 3)) ^ e := pow_le_pow_left₀ (by linarith) hp e
      _ = L.sc.x ^ ((e : ℝ) * (max L.Ct 5 + 3)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, mul_comm]
  have h2 : C * szPol L ^ e ≤ L.sc.x * szPol L ^ e := mul_le_mul_of_nonneg_right hxC (by positivity)
  have h3 : L.sc.x * szPol L ^ e ≤ L.sc.x * L.sc.x ^ ((e : ℝ) * (max L.Ct 5 + 3)) :=
    mul_le_mul_of_nonneg_left h1 hx0.le
  have h4 : L.sc.x * L.sc.x ^ ((e : ℝ) * (max L.Ct 5 + 3)) = L.sc.x ^ ((e : ℝ) * (max L.Ct 5 + 3) + 1) := by
    rw [Real.rpow_add hx0, Real.rpow_one, mul_comm]
  exact mul_le_mul_of_nonneg_right (h2.trans (h3.trans h4.le)) (by linarith)
end _root_.Formalism.MainNotions.DIV.Proofs
end Formalism.MainNotions.DIV.Proofs.HHParts
