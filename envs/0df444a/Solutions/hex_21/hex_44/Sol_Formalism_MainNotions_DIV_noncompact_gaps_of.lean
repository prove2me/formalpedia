-- Prove2me | solution 1 for Formalism.MainNotions.DIV.noncompact_gaps_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:18:17.939972+00:00
-- url     : https://prove2.me/submissions/4e596d73-a19c-42be-a8ca-a15379c76465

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
import Theorems.hex_ed.hex_bc.Thm_Formalism_MainNotions_DIV_steps_sum
import Theorems.hex_94.hex_a0.Thm_Formalism_MainNotions_DIV_sgR_step
import Theorems.hex_ac.hex_b9.Thm_Formalism_MainNotions_DIV_kapW_sub_bar
import Theorems.hex_f2.hex_f8.Thm_Formalism_MainNotions_DIV_sgR_step_low
import Theorems.hex_6e.hex_7f.Thm_Formalism_MainNotions_DIV_six_le_h0
import Theorems.hex_40.hex_e1.Thm_Formalism_MainNotions_DIV_minimalGap_le_first_lowerRowParameter
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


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
variable (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) (hK : DV.KapDef D) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m)
include P hK h1 h2
namespace Formalism.MainNotions.DIV
theorem _root_.solution (τ : D.what₂.Tau) (hw : L.sc.w'' D.R.n ≤ DV.wSz D j τ) (i l : Fin D.R.r)
    (hi : i.1 < (D.R.sigW j).1) (hl : (D.R.sigW j).1 ≤ l.1) :
    LevelStarExponents.h0 L ≤ (DV.kapW D j τ i : ℝ) - DV.kapW D j τ l := by
  have hp : (D.R.sigW j).1 = D.R.k + j - 1 := rfl
  have hr : D.R.r = D.R.k + D.R.m - 1 := rfl
  have hk := D.R.m_add_three_le_k
  have h6 := six_le_h0 D L P
  have hD : (0 : ℝ) ≤ 4 * ((D.s.Del : ℚ) : ℝ) := by
    have : (0 : ℝ) < ((D.s.Del : ℚ) : ℝ) := by exact_mod_cast D.s.Del_pos
    linarith
  have st : ∀ a, 0 ≤ a → a + 1 < D.R.r → (0 : ℝ) ≤ sgR D τ a - sgR D τ (a + 1) := fun a _ ha =>
    sgR_step D L P τ 0 hD (by linarith) (fun hm => le_trans (by linarith) (minimalGap_le_first_lowerRowParameter D L P j h1 h2 τ hw hm)) a ha
  obtain ⟨p', hp'⟩ : ∃ p', (D.R.sigW j).1 = p' + 1 := ⟨D.R.k + j - 2, by omega⟩
  have s1 := steps_sum (sgR D τ) 0 D.R.r 0 st i.1 (Nat.zero_le _) p' (by omega) (by have := l.2; omega)
  have s2 := sgR_step_low D L P τ p' (by omega) (by have := l.2; omega)
  have s3 := steps_sum (sgR D τ) 0 D.R.r 0 st (p' + 1) (Nat.zero_le _) l.1 (by omega) l.2
  rw [kapW_sub_bar D hK j h1 h2 τ i l hi hl]
  have c4 : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
  have c6 : (l.1 : ℝ) + 2 ≤ (D.R.k : ℝ) + D.R.m := by
    exact_mod_cast (by have := l.2; omega : l.1 + 2 ≤ D.R.k + D.R.m)
  linarith
end Formalism.MainNotions.DIV
