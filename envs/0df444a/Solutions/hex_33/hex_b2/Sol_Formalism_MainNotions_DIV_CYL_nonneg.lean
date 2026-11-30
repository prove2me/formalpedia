-- Prove2me | solution 1 for Formalism.MainNotions.DIV.CYL_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:50:38.172907+00:00
-- url     : https://prove2.me/submissions/0164b90d-c957-4d71-bfc4-4d43a04b8016

import Mathlib
import Definitions.hex_d5.hex_36.Def_Formalism_SharpRestriction_Divisibility_FlipOneTwo
import Definitions.hex_49.hex_9b.Def_Formalism_DegreeFormula_PointDegree_FlagDeg
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_fa.hex_c2.Def_Formalism_SharpRestriction_Divisibility_IntegralModelsLocalData
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_81.hex_71.Def_Formalism_GelfandTransference_HadamardGelfand_Transference
import Definitions.hex_28.hex_80.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_LogDiscriminantLeSquareSizeFamily
import Theorems.hex_7b.hex_ec.Thm_Formalism_MainNotions_FamCore_exists_pt
import Theorems.hex_8a.hex_c4.Thm_Formalism_MainNotions_FamP_params_CYL
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
namespace Formalism.MainNotions.DIV
theorem _root_.solution : 0 ≤ Fm.CYL := by
  obtain ⟨y, -, h1, -, ⟨i⟩⟩ := Fm.exists_pt 0
  obtain ⟨Y, hY1, -, hY3, -⟩ := (Fm.params _ h1 i).g_Y
  rw [Fm.params_CYL _ h1 i] at hY3
  have hx1 := (Fm.L _ i).sc.one_lt_alt
  have hL1 : 1 ≤ (Fm.L _ i).sc.L := by
    unfold Scale.L; exact Real.one_le_rpow hx1.le (Fm.L _ i).sc.eps_pos.le
  have hb1 : 1 ≤ (Fm.L _ i).sc.b := by unfold Scale.b; exact Real.one_le_exp (by linarith)
  have hk1 : (1 : ℝ) ≤ (Fm.D _ i).R.k := by
    have : 1 ≤ (Fm.D _ i).R.k := by have := (Fm.D _ i).R.m_add_three_le_k; omega
    exact_mod_cast this
  have hY : 1 ≤ Y := le_trans (one_le_pow₀ (by nlinarith)) hY1
  have h0 := Real.log_nonneg hY
  by_contra hneg
  push Not at hneg
  nlinarith
end Formalism.MainNotions.DIV
