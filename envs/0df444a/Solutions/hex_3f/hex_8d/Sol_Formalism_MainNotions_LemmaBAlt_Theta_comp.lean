-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.Theta_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:21:00.001136+00:00
-- url     : https://prove2.me/submissions/3052fc7a-451c-433c-9e90-16580d9f5d46

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Theorems.hex_7c.hex_e0.Thm_Formalism_MainNotions_LemmaBAlt_sigMat_apply
import Theorems.hex_27.hex_27.Thm_Formalism_MainNotions_LemmaBAlt_sigMat_mul
import Theorems.hex_24.hex_f7.Thm_Formalism_MainNotions_LemmaBAlt_Theta_X
import Theorems.hex_a2.hex_16.Thm_Formalism_MainNotions_LemmaBAlt_Theta_C
import Theorems.hex_80.hex_d0.Thm_Formalism_MainNotions_LemmaBAlt_liftSubst_X_vec
import Theorems.hex_fb.hex_d0.Thm_Formalism_MainNotions_LemmaBAlt_liftSubst_X_cov
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable (p f : ℕ) [Fact p.Prime] {k : ℕ}
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra (WF p f) O]
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution {ι : Type} (w : O) (LL : LiftLetters ι) (r : ℕ)
    (g g' : Matrix (Fin k) (Fin k) (WF p f)) (hg : IsGLW g) (hg' : IsGLW g') (A : ι → Fin k → Fin k → O)
    (hA : ∀ l c b, dW O w LL r l b * A l c b = dW O w LL r l c * NO p f O LL g g' l c b) :
    (Theta O A).comp (liftSubst p f O w r LL g) = liftSubst p f O w r LL g' := by
  apply MvPolynomial.algHom_ext
  rintro ⟨l, a⟩
  rw [AlgHom.comp_apply]
  by_cases hv : LL.vec l = true
  · rw [liftSubst_X_vec p f O w LL r g hg l a hv, liftSubst_X_vec p f O w LL r g' hg' l a hv]
    simp only [map_sum, map_mul, Theta_C, Theta_X, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    have hNO : ∀ b, NO p f O LL g g' l c b = psiO p f O (LL.pos l) ((g'⁻¹ * g) c b) := by
      intro b
      unfold NO
      rw [if_pos hv]
    have hterm : ∀ b, C (algebraMap O (KK O) (dW O w LL r l b)) * (X (l, c) * C (algebraMap O (KK O) (A l c b))) *
          C (sigMat p f O g⁻¹ (LL.pos l) b a) =
        X (l, c) * C (algebraMap O (KK O) (dW O w LL r l c) * sigMat p f O (g'⁻¹ * g) (LL.pos l) c b *
          sigMat p f O g⁻¹ (LL.pos l) b a) := by
      intro b
      have h1 := congrArg (fun x => (C (algebraMap O (KK O) x) : MvPolynomial (ι × Fin k) (KK O))) (hA l c b)
      simp only [map_mul, hNO] at h1
      rw [sigMat_apply p f O (g'⁻¹ * g)]
      simp only [map_mul]
      linear_combination (X (l, c) * C (sigMat p f O g⁻¹ (LL.pos l) b a)) * h1
    simp only [hterm]
    rw [← Finset.mul_sum, ← map_sum]
    have hsum : ∑ b, algebraMap O (KK O) (dW O w LL r l c) * sigMat p f O (g'⁻¹ * g) (LL.pos l) c b *
        sigMat p f O g⁻¹ (LL.pos l) b a = algebraMap O (KK O) (dW O w LL r l c) * sigMat p f O g'⁻¹ (LL.pos l) c a := by
      simp only [mul_assoc]
      rw [← Finset.mul_sum, ← Matrix.mul_apply, ← sigMat_mul, mul_assoc, Matrix.mul_nonsing_inv g hg, mul_one]
    rw [hsum, map_mul]
    ring
  · have hv' : LL.vec l = false := by simpa using hv
    rw [liftSubst_X_cov p f O w LL r g l a hv', liftSubst_X_cov p f O w LL r g' l a hv']
    simp only [map_sum, map_mul, Theta_C, Theta_X, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    have hNO : ∀ b, NO p f O LL g g' l c b = psiO p f O (LL.pos l) ((g⁻¹ * g') b c) := by
      intro b
      unfold NO
      rw [if_neg hv]
    have hterm : ∀ b, C (algebraMap O (KK O) (dW O w LL r l b)) * (X (l, c) * C (algebraMap O (KK O) (A l c b))) *
          C (sigMat p f O g (LL.pos l) a b) =
        X (l, c) * C (algebraMap O (KK O) (dW O w LL r l c) * sigMat p f O g (LL.pos l) a b *
          sigMat p f O (g⁻¹ * g') (LL.pos l) b c) := by
      intro b
      have h1 := congrArg (fun x => (C (algebraMap O (KK O) x) : MvPolynomial (ι × Fin k) (KK O))) (hA l c b)
      simp only [map_mul, hNO] at h1
      rw [sigMat_apply p f O (g⁻¹ * g')]
      simp only [map_mul]
      linear_combination (X (l, c) * C (sigMat p f O g (LL.pos l) a b)) * h1
    simp only [hterm]
    rw [← Finset.mul_sum, ← map_sum]
    have hsum : ∑ b, algebraMap O (KK O) (dW O w LL r l c) * sigMat p f O g (LL.pos l) a b *
        sigMat p f O (g⁻¹ * g') (LL.pos l) b c = algebraMap O (KK O) (dW O w LL r l c) * sigMat p f O g' (LL.pos l) a c := by
      simp only [mul_assoc]
      rw [← Finset.mul_sum, ← Matrix.mul_apply, ← sigMat_mul, ← mul_assoc, Matrix.mul_nonsing_inv g hg, one_mul]
    rw [hsum, map_mul]
    ring
end Formalism.MainNotions.LemmaBAlt
