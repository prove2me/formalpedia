-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.HHParts.sumT_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:03:20.260136+00:00
-- url     : https://prove2.me/submissions/cc378322-e9b9-4cf3-b8c4-f65b3d66613d

import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Theorems.hex_d0.hex_57.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_sc_L_pos
import Theorems.hex_8f.hex_0f.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_szPol
import Theorems.hex_4c.hex_9e.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_m_le
import Theorems.hex_f2.hex_a0.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_L_le
import Theorems.hex_2f.hex_bf.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_b
import Theorems.hex_66.hex_62.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_aT_bounds
import Theorems.hex_a1.hex_3b.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_sum_card_le
import Theorems.hex_41.hex_d8.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_card_TT
import Theorems.hex_2a.hex_08.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_poly_pow_mul_b_le_ninth
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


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
theorem _root_.solution (hK : SizeK L) (hTT : SizeTT L) (CTu : ℝ)
    (hTu : ∀ u, Real.log ((D.mem u).A.T : ℝ) ≤ CTu * D.R.m * L.sc.L) (u : D.what₂.Word) :
    (∑ t : D.host.TT, (L.aT t : ℝ) * Real.log ((D.mem u).A.T : ℝ)) ≤ 2 * |CTu| * szPol L ^ 9 * L.sc.b := by
  have hP := one_le_szPol L
  have hb := one_le_b L
  have hB : ∀ t ∈ (Finset.univ : Finset D.host.TT), (L.aT t : ℝ) * Real.log ((D.mem u).A.T : ℝ) ≤
      2 * (szPol L * L.sc.b) * (|CTu| * szPol L * szPol L) := by
    intro t _
    obtain ⟨a0, a1⟩ := aT_bounds hK t
    have h1 : Real.log ((D.mem u).A.T : ℝ) ≤ |CTu| * szPol L * szPol L := by
      refine (hTu u).trans ?_
      have hm := m_le L; have hL := L_le L
      have hm0 : (0:ℝ) ≤ D.R.m := Nat.cast_nonneg _
      have hL0 := (sc_L_pos L).le
      have e1 : CTu * D.R.m * L.sc.L ≤ |CTu| * D.R.m * L.sc.L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hm0) hL0
      have e2 : |CTu| * D.R.m * L.sc.L ≤ |CTu| * szPol L * szPol L := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hm (abs_nonneg _)) hL hL0 (by positivity)
      linarith
    rcases le_or_gt (Real.log ((D.mem u).A.T : ℝ)) 0 with hl | hl
    · have : (L.aT t : ℝ) * Real.log ((D.mem u).A.T : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos a0 hl
      have : 0 ≤ 2 * (szPol L * L.sc.b) * (|CTu| * szPol L * szPol L) := by positivity
      linarith
    · exact mul_le_mul a1 h1 hl.le (by positivity)
  have s := sum_card_le (L := L) _ _ _ (by positivity) (card_TT hTT) hB
  have e : szPol L * (2 * (szPol L * L.sc.b) * (|CTu| * szPol L * szPol L)) = 2 * |CTu| * (szPol L ^ 4 * L.sc.b) := by ring
  have := poly_pow_mul_b_le_ninth (L := L) (a := 4) (by norm_num)
  have hc : 0 ≤ 2 * |CTu| := by positivity
  nlinarith
end Formalism.MainNotions.DIV.Proofs.HHParts
