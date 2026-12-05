-- Prove2me | solution 1 for GlobalTheory.RunJoin.InhAll.wL_size_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T22:50:20.223571+00:00
-- url     : https://prove2.me/submissions/f081ec40-06c4-4f54-a5b5-459f89495709

import Mathlib
import Definitions.hex_2d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PageOKRun
import Definitions.hex_1c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeOfSqLeFMulR
import Definitions.hex_25.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_N0LeNs
import Theorems.hex_16.hex_74.Thm_GlobalTheory_RunJoin_InhAll_one_le_mu
import Theorems.hex_5d.hex_33.Thm_GlobalTheory_RunJoin_InhAll_mu_le_r
import Theorems.hex_5a.hex_4b.Thm_GlobalTheory_RunJoin_InhAll_size_eq
import Theorems.hex_c2.hex_4a.Thm_GlobalTheory_RunJoin_InhAll_DF_wL_le
import Theorems.hex_57.hex_6f.Thm_GlobalTheory_RunJoin_InhAll_extra_le
import Theorems.hex_c7.hex_af.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_Rn_sL
import Theorems.hex_67.hex_e2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_RunN_DF_wL_le
import Theorems.hex_d7.hex_5f.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_eQ
import Theorems.hex_c9.hex_f2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_rn_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RunJoin GlobalTheory.RunJoin.InhAll
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Num GlobalTheory.RunJoin GlobalTheory.RunJoin.Inh
open GlobalTheory.Survey.NumericBoundConstants
variable {D : D7} {j : ℕ}
variable {L : SizeData₂ D} {P : ParameterChoice' D L}
variable (T : ParamsT D L P) (S : SizesAt L) (hZ : 10 ^ 60 ≤ zBase L) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m)
include h1 h2
namespace GlobalTheory.RunJoin.InhAll
theorem _root_.solution : (wL j (runOf T S hZ)).size * (T.TO : ℝ) ≤ 3 * ((D.R.f : ℝ) * D.R.r) * L.sc.b := by
  have R := rn_of T S hZ
  have hs := size_eq (wL j (runOf T S hZ))
  have hn : (wL j (runOf T S hZ)).n = T.nWn := rfl
  have hD0 := DF_wL_le (runOf T S hZ) h1 h2
  rw [eQ T S hZ] at hD0
  have hD : (DF (wL j (runOf T S hZ)) : ℝ) ≤ (D.R.f : ℝ) * D.R.r *
      ((q0N T : ℝ) + D.R.r * ((T.TO : ℝ) + ((T.Dp : ℝ) + 2) + 2 * D.R.r)) := hD0
  have hAn : 0 ≤ (D.R.f : ℝ) * D.R.r * (T.nWn : ℝ) := by positivity
  have hL := R.sL (s := (D.R.f : ℝ) * D.R.r *
      ((q0N T : ℝ) + D.R.r * ((T.TO : ℝ) + ((T.Dp : ℝ) + 2) + 2 * D.R.r)) + 1) (by linarith)
  have hE := extra_le R (mu_le_r (D := D) (j := j))
  have hmu := one_le_mu (D := D) (j := j)
  have hTO : (0 : ℝ) ≤ T.TO := by positivity
  have hD' := mul_le_mul_of_nonneg_right hD hTO
  have hP : 0 ≤ mu D j * ((D.R.f : ℝ) * D.R.r) * (T.nP : ℝ) :=
    mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
  rw [hs, hn]
  nlinarith [hD', hL, hE, hP]
end GlobalTheory.RunJoin.InhAll
