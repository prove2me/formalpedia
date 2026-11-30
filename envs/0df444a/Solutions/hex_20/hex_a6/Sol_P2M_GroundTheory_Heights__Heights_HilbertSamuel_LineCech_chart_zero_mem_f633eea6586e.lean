-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_chart_zero_mem_f633eea6586e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:58:57.537862+00:00
-- url     : https://prove2.me/submissions/5220a566-0d05-4780-ad3d-e2a3f93519e2

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_ed.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModel
import Definitions.hex_3a.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_LiftModelLineInhabitant
import Theorems.hex_80.hex_01.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_cechDifferential_fullCell_8ce6113fe3e5
import Theorems.hex_27.hex_45.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_cellRes_mk_ef08d55baac7
import Theorems.hex_72.hex_64.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_cellMonoid_le_fullCell_2a96ec3146a0
import Theorems.hex_04.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_X_mem_cellMon_9a60013d2d26
import Theorems.hex_b6.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_isMultiHomog_X_pow_afc2fd70958c
import Theorems.hex_5f.hex_66.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_mem_quotPart_6eaf21abacaa
import Theorems.hex_79.hex_98.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_mk_smul_quot_096c885dec01
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.LineCech
noncomputable section
variable (S : Type) [CommRing S]
variable {S}
variable (S)
variable {S}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.LineCech
theorem _root_.solution (c : Unit → ℤ) (i j n : ℕ) (hn : c () + i = n) (p : MRingOver S L)
    (hp : IsMultiHomog p (fun _ => n)) (hT : Xc S 0 ^ i * Xc S 1 ^ j ∈ KH.cellMon S c01.1) :
    LocalizedModule.mk (Ideal.Quotient.mk ⊥ (Xc S 1 ^ j * p) : QM S) (⟨_, hT⟩ : KH.cellMon S c01.1) ∈ cobAt S c := by
  classical
  let w : KH.CechC S L (QM S) 0 := fun J => if h : (0 : Fin 2) ∈ J.1 () then
    -LocalizedModule.mk (Ideal.Quotient.mk ⊥ p) ⟨Xc S 0 ^ i,
      pow_mem (X_mem_cellMon h) i⟩ else 0
  refine ⟨w, ?_, ?_⟩
  · refine Submodule.mem_pi.mpr fun J _ => ?_
    show (if h : (0 : Fin 2) ∈ J.1 () then _ else 0) ∈ _
    split_ifs with h
    · refine neg_mem ?_
      exact Submodule.subset_span ⟨_, _, fun _ => i, isMultiHomog_X_pow 0 i,
        mem_quotPart p _ n (by simp only [Pi.add_apply]; omega) hp, rfl⟩
    · exact zero_mem _
  · change KH.cechD S L (QM S) 0 w c01 = _
    have h0 : (0 : Fin 2) ∉ (face 0).1 () := by decide
    have h1 : (0 : Fin 2) ∈ (face 1).1 () := by decide
    rw [cechDifferential_fullCell]
    show KH.cellRes S (QM S) (face 0).1 c01.1 (if h : (0 : Fin 2) ∈ (face 0).1 () then _ else 0) -
      KH.cellRes S (QM S) (face 1).1 c01.1 (if h : (0 : Fin 2) ∈ (face 1).1 () then _ else 0) = _
    rw [dif_neg h0, dif_pos h1, map_zero, zero_sub, map_neg, neg_neg,
      cellRes_mk S _ _ (cellMonoid_le_fullCell S 1)]
    refine LocalizedModule.mk_eq.mpr ⟨1, ?_⟩
    simp only [one_smul, Submonoid.smul_def, mk_smul_quot]
    congr 1
    ring
end GroundTheory.Heights₂.Heights.HilbertSamuel.LineCech
