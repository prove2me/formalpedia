-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_kosD_mem_kosPart_5d49f38ddc42
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:29:59.17957+00:00
-- url     : https://prove2.me/submissions/c3872f88-4063-429c-b0cf-bff5331fe9cd

import Mathlib
import Definitions.hex_f3.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCech
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_04.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKoszulCechComplex
import Theorems.hex_7f.hex_12.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_frontCell_sub_29d18814410a
import Theorems.hex_15.hex_83.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_cellRes_mem_locPart_1e640df25711
import Theorems.hex_12.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_kosExt_of_card_5ad46d83e60e
import Theorems.hex_25.hex_60.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_kosD_apply_bd25c3afba9c
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_8c.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_cellMon_mono_db6bb9ec07e6
import Theorems.hex_1c.hex_66.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_locPart_mul_dbd453cbd873
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechComplex
set_option linter.unusedSectionVars false
open KoszulCech GenTwistGenerated
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechComplex
theorem _root_.solution {V : Ideal (MRingOver S ι)} {α : K → ℤ} {R : ℕ}
    {z : Fin R → KH.CechC S ι (MRingOver S ι ⧸ V) 0} (hz : ∀ j, z j ∈ KH.cechZc ι (KH.quotPart S V) α 0)
    (c : K → ℤ) (p n : ℕ) (φ : KosC S ι V R (p + 1) n) (hφ : φ ∈ kosPart S ι V R α c (p + 1) n) :
    kosD z p n φ ∈ kosPart S ι V R α c p n := by
  simp only [kosPart, KH.cechCc, Submodule.mem_toAddSubgroup, Submodule.mem_pi, Set.mem_univ,
    true_implies] at hφ ⊢
  have hr : ∀ j (I : KH.Cell K ι n), restrict0 (z j) I ∈ KH.locPart ι (KH.quotPart S V) (KH.cellMon S I.1) α :=
    fun j I => cellRes_mem_locPart (cellMon_mono (frontCell_sub I))
      (Submodule.mem_pi.mp (hz j).1 (frontCell I) (Set.mem_univ _))
  have e : α + (c - ((p + 1 : ℕ) : ℤ) • α) = c - (p : ℤ) • α := by
    funext k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  intro J I
  rw [kosD_apply]
  refine Submodule.sum_mem _ fun j _ => ?_
  split_ifs with h
  · exact Submodule.zero_mem _
  · have hx : restrict0 (z j) I * kosExt φ (insert j J.1) I ∈
        KH.locPart ι (KH.quotPart S V) (KH.cellMon S I.1) (c - (p : ℤ) • α) := by
      rw [← e]
      refine locPart_mul (hr j I) ?_
      rw [kosExt_of_card φ (by rw [Finset.card_insert_of_notMem h, J.2])]
      exact hφ _ I
    convert zsmul_mem hx (kosSign J.1 j) using 1
    exact (zsmul_eq_mul (restrict0 (z j) I * kosExt φ (insert j J.1) I) (kosSign J.1 j)).symm
end GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechComplex
