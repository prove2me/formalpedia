-- Prove2me | solution 2 for P2M_GlobalTheory_LvT_WtSign_w___le_b_edb1af6d8560
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:43:23.136208+00:00
-- url     : https://prove2.me/submissions/eb662e09-020b-4e01-811d-79e6c2c186ae

import Mathlib
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
import Definitions.hex_a8.hex_db.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyThickCardLeCyclicOrder
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_d1.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EFirstGeOfULastNonpos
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
open Formalism.BasicNotions Classical NumberField GlobalTheory.LvT
open Formalism.MainNotions.product_first_zeroth_parts (tops)
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.WtSign
variable {D : D7} {u : D.what₂.Word}
namespace GlobalTheory.LvT.WtSign
theorem _root_.solution (s : Scale) (n : ℕ) (hn : 0 < n) : s.w'' n ≤ s.b := by
  have hx : 0 < s.x := by linarith [s.one_lt_alt]
  have hb : 0 < s.b := Real.exp_pos _
  have hX : 1 ≤ s.X' := Real.one_le_exp (by positivity)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold Scale.w'' Scale.b' Scale.a
  rw [div_div, div_le_iff₀ (by positivity)]
  have h1 : 1 ≤ s.X' * n := one_le_mul_of_one_le_of_one_le hX hn'
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hx hb).le
  nlinarith
end GlobalTheory.LvT.WtSign
