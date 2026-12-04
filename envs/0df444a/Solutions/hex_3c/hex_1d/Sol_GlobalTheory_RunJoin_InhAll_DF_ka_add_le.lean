-- Prove2me | solution 1 for GlobalTheory.RunJoin.InhAll.DF_ka_add_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:20:36.538973+00:00
-- url     : https://prove2.me/submissions/ee015363-92c3-4548-9516-bbf1b2cf4f5e

import Mathlib
import Definitions.hex_2d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PageOKRun
import Definitions.hex_1c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeOfSqLeFMulR
import Definitions.hex_25.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_N0LeNs
import Theorems.hex_4a.hex_16.Thm_GlobalTheory_RunJoin_InhAll_DF_ka_le
import Theorems.hex_cd.hex_69.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_Rn_sK
import Theorems.hex_d7.hex_5f.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_eQ
import Theorems.hex_16.hex_2c.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_eTq
import Theorems.hex_cc.hex_3b.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_ekl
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
theorem _root_.solution : (DF (ka j (runOf T S hZ)) : ℝ) + 1 ≤ 4 * ((D.R.f : ℝ) * D.R.r) * L.sc.b := by
  have R := rn_of T S hZ
  have hD := DF_ka_le (runOf T S hZ) h1 h2
  rw [ekl T S hZ, eTq T S hZ, eQ T S hZ] at hD
  have hX : 0 ≤ (D.R.f : ℝ) * D.R.r * ((T.nP : ℝ) + T.TO * T.nWn) := by positivity
  apply R.sK
  nlinarith [hD, hX]
end GlobalTheory.RunJoin.InhAll
