-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.flt_Th_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:46:32.257686+00:00
-- url     : https://prove2.me/submissions/1ed06a77-2b05-4c74-ba68-dc52e623ba70

import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Theorems.hex_ed.hex_ed.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_twistMat_mul
import Theorems.hex_0d.hex_b4.Thm_Formalism_MainNotions_G_GLWeightTheory_sum_C_C_mul_sum_of_mul_eq_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {R : Type*} [CommRing R] {ι : Type*} {n : ℕ} (LL : Letters ι) (S : Set ι) (j : Fin n) :
    (MvPolynomial.map (twistSub (R := R) LL S j)).comp (flt_tay R (ι × Fin n)) =
      (flt_Th LL S j).comp (twistSub (R := R) LL S j) := by
  have h1 : twistMat R n j (-1) * twistMat R n j 1 = 1 := by
    simpa using flt_twistMat_mul R n j (-1)
  have h2 : (twistMat R n j 1).transpose * (twistMat R n j (-1)).transpose = 1 := by
    rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun v => ?_)
  · simp only [RingHom.comp_apply, flt_tay, flt_Th, twistSub, eval₂Hom_C, RingHom.coe_comp,
      Function.comp_apply, MvPolynomial.map_C]
  · simp only [RingHom.comp_apply, flt_tay, eval₂Hom_X', _root_.map_add, MvPolynomial.map_C, MvPolynomial.map_X]
    by_cases hS : v.1 ∈ S
    · cases hv : LL.vec v.1
      · have hT : twistSub LL S j (X v : MvPolynomial (ι × Fin n) R) =
            ∑ b : Fin n, C (twistMat R n j (-1) v.2 b) * X (v.1, b) := by
          simp only [twistSub, eval₂Hom_X', hS, hv, Bool.false_eq_true, ↓reduceIte]
        have hTh : ∀ b : Fin n, flt_Th LL S j (C (twistMat R n j (-1) v.2 b) * X (v.1, b)) =
            C (C (twistMat R n j (-1) v.2 b)) * C (X (v.1, b)) +
            C (C (twistMat R n j (-1) v.2 b)) * ∑ c : Fin n, C (C (twistMat R n j 1 b c)) * X (v.1, c) := by
          intro b
          simp only [flt_Th, _root_.map_mul, eval₂Hom_C, eval₂Hom_X', RingHom.coe_comp, Function.comp_apply,
            hS, hv, Bool.false_eq_true, ↓reduceIte, mul_add]
        have hY := sum_C_C_mul_sum_of_mul_eq_one (twistMat R n j (-1)).transpose (twistMat R n j 1).transpose h2
          (fun c => (X (v.1, c) : MvPolynomial (ι × Fin n) (MvPolynomial (ι × Fin n) (GLLaurent R n)))) v.2
        simp only [Matrix.transpose_apply] at hY
        rw [hT]
        simp only [_root_.map_sum, hTh, Finset.sum_add_distrib]
        rw [hY]
        simp only [_root_.map_mul, Prod.mk.eta]
      · have hT : twistSub LL S j (X v : MvPolynomial (ι × Fin n) R) =
            ∑ b : Fin n, C (twistMat R n j 1 b v.2) * X (v.1, b) := by
          simp only [twistSub, eval₂Hom_X', hS, hv, ↓reduceIte]
        have hTh : ∀ b : Fin n, flt_Th LL S j (C (twistMat R n j 1 b v.2) * X (v.1, b)) =
            C (C (twistMat R n j 1 b v.2)) * C (X (v.1, b)) +
            C (C (twistMat R n j 1 b v.2)) * ∑ c : Fin n, C (C (twistMat R n j (-1) c b)) * X (v.1, c) := by
          intro b
          simp only [flt_Th, _root_.map_mul, eval₂Hom_C, eval₂Hom_X', RingHom.coe_comp, Function.comp_apply,
            hS, hv, ↓reduceIte, mul_add]
        have hY := sum_C_C_mul_sum_of_mul_eq_one (twistMat R n j 1) (twistMat R n j (-1)) h1
          (fun c => (X (v.1, c) : MvPolynomial (ι × Fin n) (MvPolynomial (ι × Fin n) (GLLaurent R n)))) v.2
        try dsimp only at hY
        rw [hT]
        simp only [_root_.map_sum, hTh, Finset.sum_add_distrib]
        rw [hY]
        simp only [_root_.map_mul, Prod.mk.eta]
    · have hT : twistSub LL S j (X v : MvPolynomial (ι × Fin n) R) = X v := by
        simp only [twistSub, eval₂Hom_X', hS, ↓reduceIte]
      rw [hT]
      simp only [flt_Th, eval₂Hom_X', hS, ↓reduceIte]
end Formalism.MainNotions.G.GLWeightTheory
