-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_mem_mcPts_map_iff_f85e166708b4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:46:13.601995+00:00
-- url     : https://prove2.me/submissions/d10de197-9495-4709-b2f1-38a85e2cc209

import Mathlib
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_ff.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHSMTransport
import Definitions.hex_24.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKrullDimMatAct
import Definitions.hex_d7.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHSMTransport
import Theorems.hex_6e.hex_59.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HSMTransport_vanish_map_iff_d4c97512005b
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
import Theorems.hex_8e.hex_34.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_matAct_eq_zero_iff
import Theorems.hex_98.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mcPts_smul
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.HSMTransport
variable {κ : Type} [Fintype κ]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.HSMTransport
theorem _root_.solution [DecidableEq (Ix κ)] {I : Ideal (MRing (GlobalTheory κ))} (hI : IsMultiHomogIdeal (ι := GlobalTheory κ) I)
    {B B' : Matrix (Ix κ) (Ix κ) ℚ} (hBB' : B * B' = 1) {c : ℕ} (hc : c ≠ 0) {M : Ix κ → Ix κ → ℤ}
    (hM : ∀ i j, (c : ℚ) * B' i j = M i j) (w : Ix κ → ℂ) :
    w ∈ mcPts (ι := GlobalTheory κ) (I.map (subZ M)) ↔ matActC B' w ∈ mcPts (ι := GlobalTheory κ) I := by
  have hc' : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hc
  have hsm : (c : ℂ) • matActC B' w ∈ mcPts (ι := GlobalTheory κ) I ↔ matActC B' w ∈ mcPts (ι := GlobalTheory κ) I := by
    constructor
    · intro h
      have := mcPts_smul hI (fun _ => ((c : ℂ))⁻¹) (fun _ => inv_ne_zero hc') h
      convert this using 1
      funext p
      simp [hc']
    · intro h
      have := mcPts_smul hI (fun _ => (c : ℂ)) (fun _ => hc') h
      convert this using 1
      funext p
      rfl
  rw [← hsm, mem_mcPts_iff_pts, mem_mcPts_iff_pts]
  simp only [pts, conePts, Set.mem_ofPred_eq]
  rw [vanish_map_iff, intAct_eqC hM]
  refine and_congr_left' ?_
  rw [Ne, Ne, smul_eq_zero, not_or]
  simp only [hc', not_false_eq_true, true_and]
  exact not_congr (matAct_eq_zero_iff hBB' w).symm
end GroundTheory.Heights₂.Heights.HilbertSamuel.HSMTransport
