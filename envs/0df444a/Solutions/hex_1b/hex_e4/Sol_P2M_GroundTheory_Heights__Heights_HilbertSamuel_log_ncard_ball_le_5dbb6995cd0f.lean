-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_log_ncard_ball_le_5dbb6995cd0f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:32:18.964382+00:00
-- url     : https://prove2.me/submissions/26d7a73e-352d-4697-9e4a-9a940980819a

import Mathlib
import Definitions.hex_04.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEuclideanSections
import Definitions.hex_77.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLatticeCount
import Definitions.hex_aa.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallBallVolume
import Definitions.hex_4e.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_UnipotentCharacter
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_06.hex_da.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LatticeCount_proof_96f4545b8f38
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_e5.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallBallVolume_proof_7c05c00ac1b9
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Asymptotics Module
noncomputable section
variable {r : ℕ}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
theorem _root_.solution (L : Submodule ℤ (EuclideanSpace ℝ (Fin r))) [DiscreteTopology L] [IsZLattice ℝ L]
    {c : ℝ} (hc : 0 ≤ c) (B : ShortLatticeBasis L c) :
    {x | x ∈ L ∧ ‖x‖ ≤ (1 : ℝ)}.Finite ∧
      Real.log ({x | x ∈ L ∧ ‖x‖ ≤ (1 : ℝ)}.ncard : ℝ) ≤
        Real.log 6 + r * Real.log (1 + r * c) - Real.log (ZLattice.covolume L) := by
  obtain ⟨hfin, hcount⟩ := LatticeCount.proof (EuclideanSpace ℝ (Fin r)) L c 1 B zero_le_one
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin r)) = r := finrank_euclideanSpace_fin
  rw [hdim] at hcount
  have hV := SmallBallVolume.proof r
  have hN1 : (1 : ℝ) ≤ ({x | x ∈ L ∧ ‖x‖ ≤ (1 : ℝ)}.ncard : ℝ) := by
    have : 0 < {x | x ∈ L ∧ ‖x‖ ≤ (1 : ℝ)}.ncard :=
      (Set.ncard_pos hfin).2 ⟨0, L.zero_mem, by simp⟩
    exact_mod_cast this
  have hcov := ZLattice.covolume_pos L
  have hq : 0 < (1 + (r : ℝ) * c) ^ r := by positivity
  refine ⟨hfin, ?_⟩
  have h1 : ({x | x ∈ L ∧ ‖x‖ ≤ (1 : ℝ)}.ncard : ℝ) ≤ 6 * (1 + (r : ℝ) * c) ^ r / ZLattice.covolume L := by
    rw [le_div_iff₀ hcov]
    calc _ ≤ unitBallVolume r * (1 + (r : ℝ) * c) ^ r := hcount
      _ ≤ 6 * (1 + (r : ℝ) * c) ^ r := mul_le_mul_of_nonneg_right hV hq.le
  calc _ ≤ Real.log (6 * (1 + (r : ℝ) * c) ^ r / ZLattice.covolume L) :=
        Real.log_le_log (by linarith) h1
    _ = _ := by
      rw [Real.log_div (by positivity) hcov.ne', Real.log_mul (by norm_num) hq.ne', Real.log_pow]
end GroundTheory.Heights₂.Heights.HilbertSamuel
