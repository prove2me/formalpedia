-- Prove2me | Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
-- name    : Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T15:19:41.48102+00:00
-- url     : https://prove2.me/theorems/35bc4c48-7870-5797-81c8-7f2d15c80b80
-- title:
--   Counting Statement Reduction
-- statement:
--   Definitions and structural lemmas for Counting Statement Reduction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Theorems.hex_62.hex_35.Thm_Bl_ClearingDenominators_goal1
import Theorems.hex_88.hex_03.Thm_Bl_FirstBlockLemmaE_goal1
import Theorems.hex_ed.hex_5d.Thm_Bl_general_b_fact_left_alt_form_goal1
import Theorems.hex_01.hex_b7.Thm_Bl_general_b_fact_left_bis_form_goal1
import Theorems.hex_1b.hex_28.Thm_Bl_general_b_fact_left_version_goal1
import Theorems.hex_56.hex_23.Thm_Bl_general_b_fact_right_ter_form_goal1
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_9d.hex_1b.Thm_Formalism_GM_FrozenVariableComponents_comb_castSucc
import Theorems.hex_6e.hex_62.Thm_Formalism_GM_FrozenVariableComponents_comb_last
import Theorems.hex_10.hex_3f.Thm_Formalism_GM_FrozenVariableComponents_etaPart_apply
import Theorems.hex_68.hex_34.Thm_Formalism_GM_FrozenVariableComponents_etaPart_comb
import Theorems.hex_9d.hex_6b.Thm_Formalism_GM_FrozenVariableComponents_llPart_apply
import Theorems.hex_dc.hex_c6.Thm_Formalism_GM_FrozenVariableComponents_llPart_comb
import Theorems.hex_b5.hex_1f.Thm_Formalism_GM_GammaExpansion_IsPD_congr
import Theorems.hex_37.hex_3a.Thm_Formalism_GM_GammaExpansion_IsPD_mul
import Theorems.hex_3b.hex_cb.Thm_Formalism_GM_M_FB_evVal_castSucc
import Theorems.hex_b5.hex_f9.Thm_Formalism_GM_M_FB_evVal_last
import Theorems.hex_7a.hex_72.Thm_Formalism_GM_M_FB_ext_castSucc
import Theorems.hex_27.hex_4e.Thm_Formalism_GM_M_FB_ext_last
import Theorems.hex_12.hex_5c.Thm_Formalism_GM_M_FB_res_apply
import Theorems.hex_f0.hex_3f.Thm_Formalism_GM_M_FB_res_ext
import Theorems.hex_21.hex_b4.Thm_Formalism_GM_M_FB_snoc_deg_castSucc
import Theorems.hex_65.hex_e6.Thm_Formalism_GM_M_FB_snoc_deg_last
import Theorems.hex_47.hex_68.Thm_Formalism_GM_M_FB_snoc_vec_castSucc
import Theorems.hex_0d.hex_48.Thm_Formalism_GM_M_FB_snoc_vec_last
import Theorems.hex_25.hex_07.Thm_Formalism_GM_QuotientRingDecomposition_E_apply
import Theorems.hex_af.hex_d3.Thm_Formalism_GM_QuotientRingDecomposition_divQ_apply
import Theorems.hex_8b.hex_b2.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_congr
import Theorems.hex_be.hex_78.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_mul
import Theorems.hex_b7.hex_4a.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_prod
import Theorems.hex_e8.hex_f5.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_congr
import Theorems.hex_ca.hex_8d.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_mul
import Theorems.hex_18.hex_a4.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_mul
import Theorems.hex_b9.hex_7f.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_prod
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_fb.hex_8b.Thm_Formalism_MainNotions_G_GLWeightTheory_weightSpace_independent
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_4d.Thm_P2M_Formalism_GM_leadingTermLemmas_map_smul__bc719bbdb6cf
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
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_castSucc
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_last
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_comb
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_comb
attribute [local simp] Formalism.GM.M.FB.evVal_castSucc
attribute [local simp] Formalism.GM.M.FB.evVal_last
attribute [local simp] Formalism.GM.M.FB.ext_castSucc
attribute [local simp] Formalism.GM.M.FB.ext_last
attribute [local simp] Formalism.GM.M.FB.res_apply
attribute [local simp] Formalism.GM.M.FB.res_ext
attribute [local simp] Formalism.GM.M.FB.snoc_deg_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_deg_last
attribute [local simp] Formalism.GM.M.FB.snoc_vec_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_vec_last
attribute [local simp] Formalism.GM.QuotientRingDecomposition.E_apply
attribute [local simp] Formalism.GM.QuotientRingDecomposition.divQ_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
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
namespace Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.GM Formalism.GM.M Formalism.InvariantFactorPaths.PW Formalism.InvariantFactorPaths.L4 Finset
end Formalism.MainNotions.G.CountingStatementReduction
namespace Formalism.MainNotions.G.CountingStatementReduction
open MvPolynomial Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
section General
variable {R A A' : Type} [CommRing R] [CommRing A] [Algebra R A] [CommRing A'] [Algebra R A'] {n : ℕ}
theorem aeval_genMat_det (M : Matrix (Fin n) (Fin n) A) :
    aeval (fun x : Fin n × Fin n => M x.1 x.2) (genMat R n).det = M.det := by
  rw [AlgHom.map_det]
  congr 1
  ext i j
  simp [genMat]
theorem evalG_alg (g : Matrix (Fin n) (Fin n) A)
    (hg : IsUnit (aeval (fun x : Fin n × Fin n => g x.1 x.2) (genMat R n).det))
    (P : MvPolynomial (Fin n × Fin n) R) :
    evalG (R := R) g hg (algebraMap _ (GLCoord R n) P) = aeval (fun x : Fin n × Fin n => g x.1 x.2) P := by
  unfold evalG
  exact IsLocalization.Away.lift_eq _ hg P
end General
section Universal
variable (O : Type) [CommRing O] [IsDomain O] (n : ℕ)
abbrev UV (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n × Fin n)
def uB : Matrix (Fin n) (Fin n) (MvPolynomial (UV n) O) := fun i j => if j ≤ i then X (Sum.inl (i, j)) else 0
def uG : Matrix (Fin n) (Fin n) (MvPolynomial (UV n) O) := fun i j => X (Sum.inr (i, j))
def uS : MvPolynomial (UV n) O := (∏ i : Fin n, X (Sum.inl (i, i))) * (uG O n).det
theorem uS_eq : uS O n = (∏ i : Fin n, X (Sum.inl (i, i))) * (uG O n).det := rfl
attribute [irreducible] uS
theorem uG_det_ne : (uG O n).det ≠ 0 := by
  have h : uG O n = (Matrix.mvPolynomialX (Fin n) (Fin n) O).map (rename (Sum.inr : Fin n × Fin n → UV n)) := by
    ext i j
    simp [uG, Matrix.mvPolynomialX]
  have h2 : ((Matrix.mvPolynomialX (Fin n) (Fin n) O).map (rename (Sum.inr : Fin n × Fin n → UV n))).det =
      rename (Sum.inr : Fin n × Fin n → UV n) (Matrix.mvPolynomialX (Fin n) (Fin n) O).det :=
    (AlgHom.map_det _ _).symm
  rw [h, h2]
  intro h0
  have := (rename_injective (Sum.inr : Fin n × Fin n → UV n) Sum.inr_injective (R := O))
    (h0.trans (map_zero _).symm)
  exact Matrix.det_mvPolynomialX_ne_zero (Fin n) O this
theorem uS_ne : uS O n ≠ 0 := by
  rw [uS_eq]
  refine mul_ne_zero ?_ (uG_det_ne O n)
  exact Finset.prod_ne_zero_iff.mpr fun i _ => X_ne_zero _
abbrev UA := Localization.Away (uS O n)
instance : IsDomain (UA O n) :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors (uS_ne O n))
def B0 : Matrix (Fin n) (Fin n) (UA O n) := (uB O n).map (algebraMap (MvPolynomial (UV n) O) (UA O n))
def G0 : Matrix (Fin n) (Fin n) (UA O n) := (uG O n).map (algebraMap (MvPolynomial (UV n) O) (UA O n))
theorem uS_unit : IsUnit (algebraMap (MvPolynomial (UV n) O) (UA O n) (uS O n)) :=
  IsLocalization.Away.algebraMap_isUnit _
theorem unit_of_dvd (q : MvPolynomial (UV n) O) (h : q ∣ uS O n) :
    IsUnit (algebraMap (MvPolynomial (UV n) O) (UA O n) q) :=
  isUnit_of_dvd_unit (map_dvd _ h) (uS_unit O n)
theorem lower_triangular_base_diag_isUnit (i : Fin n) : IsUnit (B0 O n i i) := by
  have : B0 O n i i = algebraMap (MvPolynomial (UV n) O) (UA O n) (X (Sum.inl (i, i))) := by
    simp [B0, uB]
  rw [this]
  exact unit_of_dvd O n _ ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans (Dvd.intro _ (uS_eq O n).symm))
def pt {A : Type} (b g : Matrix (Fin n) (Fin n) A) : UV n → A :=
  Sum.elim (fun x => b x.1 x.2) (fun x => g x.1 x.2)
theorem pt_unit {A : Type} [CommRing A] [Algebra O A] (b g : Matrix (Fin n) (Fin n) A)
    (hb : ∀ i, IsUnit (b i i)) (hg : IsUnit g.det) : IsUnit (aeval (pt n b g) (uS O n)) := by
  rw [uS_eq, map_mul, map_prod, AlgHom.map_det]
  refine IsUnit.mul ?_ ?_
  · have : ∀ i : Fin n, aeval (pt n b g) (X (Sum.inl (i, i)) : MvPolynomial (UV n) O) = b i i := by
      intro i; rw [aeval_X]; rfl
    simp only [this]
    exact (Finset.univ.prod_induction (fun i => b i i) IsUnit (fun _ _ h1 h2 => h1.mul h2) isUnit_one
      (fun i _ => hb i))
  · convert hg using 2
    ext i j
    simp [uG, pt]
def specR {A : Type} [CommRing A] [Algebra O A] (b g : Matrix (Fin n) (Fin n) A)
    (hb : ∀ i, IsUnit (b i i)) (hg : IsUnit g.det) : UA O n →+* A :=
  IsLocalization.Away.lift (uS O n)
    (g := (aeval (pt n b g) : MvPolynomial (UV n) O →ₐ[O] A).toRingHom) (pt_unit O n b g hb hg)
theorem specR_alg {A : Type} [CommRing A] [Algebra O A] (b g : Matrix (Fin n) (Fin n) A)
    (hb : ∀ i, IsUnit (b i i)) (hg : IsUnit g.det) (q : MvPolynomial (UV n) O) :
    specR O n b g hb hg (algebraMap (MvPolynomial (UV n) O) (UA O n) q) = aeval (pt n b g) q := by
  unfold specR
  exact IsLocalization.Away.lift_eq _ (pt_unit O n b g hb hg) q
def spec {A : Type} [CommRing A] [Algebra O A] (b g : Matrix (Fin n) (Fin n) A)
    (hb : ∀ i, IsUnit (b i i)) (hg : IsUnit g.det) : UA O n →ₐ[O] A :=
  { specR O n b g hb hg with
    commutes' := fun c => by
      show specR O n b g hb hg (algebraMap O (UA O n) c) = algebraMap O A c
      rw [IsScalarTower.algebraMap_apply O (MvPolynomial (UV n) O) (UA O n), specR_alg, AlgHom.commutes] }
end Universal
end Formalism.MainNotions.G.CountingStatementReduction
namespace Formalism.MainNotions.G.CountingStatementReduction
open MvPolynomial Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
section GlobalTheory
variable {A A' : Type} [CommRing A] [CommRing A'] {n : ℕ}
def blk (W : Fin n → A) (Dm : Matrix (Fin n) (Fin n) A) : Matrix (Fin (n + 1)) (Fin (n + 1)) A :=
  fun i j => Fin.cases (motive := fun _ => A) (Fin.cases (motive := fun _ => A) 1 W j)
    (fun i' => Fin.cases (motive := fun _ => A) 0 (fun j' => Dm i' j') j) i
def lowM (γ : A) (v : Fin n → A) (b' : Matrix (Fin n) (Fin n) A) : Matrix (Fin (n + 1)) (Fin (n + 1)) A :=
  fun i j => Fin.cases (motive := fun _ => A) (Fin.cases (motive := fun _ => A) γ (fun _ => 0) j)
    (fun i' => Fin.cases (motive := fun _ => A) (v i') (fun j' => b' i' j') j) i
variable (W : Fin n → A) (Dm : Matrix (Fin n) (Fin n) A) (γ : A) (v : Fin n → A) (b' : Matrix (Fin n) (Fin n) A)
@[simp] theorem blk_00 : blk W Dm 0 0 = 1 := rfl
@[simp] theorem blk_0s (j : Fin n) : blk W Dm 0 j.succ = W j := rfl
@[simp] theorem cornerScalarBlockMatrix_apply_succ_zero (i : Fin n) : blk W Dm i.succ 0 = 0 := rfl
@[simp] theorem blk_ss (i j : Fin n) : blk W Dm i.succ j.succ = Dm i j := rfl
@[simp] theorem lowM_00 : lowM γ v b' 0 0 = γ := rfl
@[simp] theorem lowM_0s (j : Fin n) : lowM γ v b' 0 j.succ = 0 := rfl
@[simp] theorem lowerMatrix_succ_zero (i : Fin n) : lowM γ v b' i.succ 0 = v i := rfl
@[simp] theorem lowM_ss (i j : Fin n) : lowM γ v b' i.succ j.succ = b' i j := rfl
theorem blk_det : (blk W Dm).det = Dm.det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have h : (blk W Dm).submatrix Fin.succ Fin.succ = Dm := by
    ext i j
    simp [Matrix.submatrix_apply]
  simp [h]
theorem lowM_mul_blk_00 : (lowM γ v b' * blk W Dm) 0 0 = γ := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp
theorem lowM_mul_blk_0s (j : Fin n) : (lowM γ v b' * blk W Dm) 0 j.succ = γ * W j := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp
theorem lowerMatrix_mul_block_succ_zero (i : Fin n) : (lowM γ v b' * blk W Dm) i.succ 0 = v i := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp
theorem lowM_mul_blk_ss (i j : Fin n) : (lowM γ v b' * blk W Dm) i.succ j.succ = v i * W j + (b' * Dm) i j := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.mul_apply]; simp
end GlobalTheory
def genD (O : Type) [CommRing O] (r : ℕ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) (MvPolynomial (Fin (r + 1)) (GLCoord O (r + 1))) :=
  (genMat O (r + 1)).map ((C : GLCoord O (r + 1) →+* MvPolynomial (Fin (r + 1)) (GLCoord O (r + 1))).comp
    (algebraMap (MvPolynomial (Fin (r + 1) × Fin (r + 1)) O) (GLCoord O (r + 1))))
section Eval
variable {O : Type} [CommRing O] {A : Type} [CommRing A] [Algebra O A]
theorem evalG_algebraMap {n : ℕ} (g : Matrix (Fin n) (Fin n) A)
    (hg : IsUnit (aeval (fun x : Fin n × Fin n => g x.1 x.2) (genMat O n).det)) (c : O) :
    evalG (R := O) g hg (algebraMap O (GLCoord O n) c) = algebraMap O A c := by
  rw [IsScalarTower.algebraMap_apply O (MvPolynomial (Fin n × Fin n) O) (GLCoord O n), evalG_alg, AlgHom.commutes]
variable {r : ℕ}
def resEv (W : Fin (r + 1) → A) (Dm : Matrix (Fin (r + 1)) (Fin (r + 1)) A)
    (hD : IsUnit (aeval (fun x : Fin (r + 1) × Fin (r + 1) => Dm x.1 x.2) (genMat O (r + 1)).det)) :
    MvPolynomial (Fin (r + 1)) (GLCoord O (r + 1)) →ₐ[O] A :=
  { eval₂Hom (evalG (R := O) Dm hD) W with
    commutes' := fun c => by
      show eval₂Hom (evalG (R := O) Dm hD) W (algebraMap O _ c) = algebraMap O A c
      rw [MvPolynomial.algebraMap_apply, eval₂Hom_C, evalG_algebraMap] }
def cellW {n : ℕ} (g : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (γ : Aˣ) : Fin n → A :=
  fun j => ((γ⁻¹ : Aˣ) : A) * g 0 j.succ
def cellD {n : ℕ} (g : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (γ : Aˣ) : Matrix (Fin n) (Fin n) A :=
  fun i j => g i.succ j.succ - g i.succ 0 * cellW g γ j
theorem cell_mul {n : ℕ} (g : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (γ : Aˣ) (hγ : g 0 0 = γ) :
    g = lowM (γ : A) (fun i => g i.succ 0) 1 * blk (cellW g γ) (cellD g γ) := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · rw [lowM_mul_blk_00, hγ]
  · rw [lowM_mul_blk_0s, cellW, ← mul_assoc, Units.mul_inv, one_mul]
  · rw [lowerMatrix_mul_block_succ_zero]
  · rw [lowM_mul_blk_ss, Matrix.one_mul, cellD]; ring
theorem cell_unit {n : ℕ} (g : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (γ : Aˣ) (hγ : g 0 0 = γ)
    (hg : IsUnit g.det) : IsUnit (cellD g γ).det := by
  rw [cell_mul g γ hγ, Matrix.det_mul, blk_det] at hg
  exact isUnit_of_mul_isUnit_right hg
end Eval
section Generic
variable (O : Type) [CommRing O] [IsDomain O] (n : ℕ)
theorem genMat_det_ne : (genMat O n).det ≠ 0 := Matrix.det_mvPolynomialX_ne_zero (Fin n) O
instance instDomGL : IsDomain (GLCoord O n) :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors (genMat_det_ne O n))
theorem GL_inj : Function.Injective (algebraMap (MvPolynomial (Fin n × Fin n) O) (GLCoord O n)) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors (genMat_det_ne O n))
def genG : Matrix (Fin n) (Fin n) (GLCoord O n) :=
  (genMat O n).map (algebraMap (MvPolynomial (Fin n × Fin n) O) (GLCoord O n))
theorem genG_det_unit : IsUnit (genG O n).det := by
  have h : (genG O n).det = algebraMap (MvPolynomial (Fin n × Fin n) O) (GLCoord O n) (genMat O n).det :=
    (RingHom.map_det _ _).symm
  rw [h]
  exact IsLocalization.Away.algebraMap_isUnit _
def g00 : GLCoord O (n + 1) := algebraMap (MvPolynomial (Fin (n + 1) × Fin (n + 1)) O) (GLCoord O (n + 1)) (X (0, 0))
theorem corner_entry_ne_zero : g00 O n ≠ 0 := by
  intro h
  exact X_ne_zero (R := O) _ (GL_inj O (n + 1) (h.trans (map_zero _).symm))
abbrev CA := Localization.Away (g00 O n)
instance instDomCA : IsDomain (CA O n) :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors (corner_entry_ne_zero O n))
def iotaA : GLCoord O (n + 1) →ₐ[O] CA O n := IsScalarTower.toAlgHom O (GLCoord O (n + 1)) (CA O n)
def genA : Matrix (Fin (n + 1)) (Fin (n + 1)) (CA O n) := (genG O (n + 1)).map (iotaA O n)
def gam : (CA O n)ˣ := (IsLocalization.Away.algebraMap_isUnit (S := CA O n) (g00 O n)).unit
theorem genA_00 : genA O n 0 0 = gam O n := by
  simp [genA, genG, genMat, gam, g00, iotaA]
  rfl
theorem genA_det_unit : IsUnit (genA O n).det := by
  have h : (genA O n).det = iotaA O n (genG O (n + 1)).det := (AlgHom.map_det _ _).symm
  rw [h]
  exact (genG_det_unit O (n + 1)).map _
theorem genA_unit : IsUnit (aeval (fun x : Fin (n + 1) × Fin (n + 1) => genA O n x.1 x.2) (genMat O (n + 1)).det) := by
  rw [aeval_genMat_det]; exact genA_det_unit O n
def cW : Fin n → CA O n := cellW (genA O n) (gam O n)
def cD : Matrix (Fin n) (Fin n) (CA O n) := cellD (genA O n) (gam O n)
theorem cD_unit : IsUnit (aeval (fun x : Fin n × Fin n => cD O n x.1 x.2) (genMat O n).det) := by
  rw [aeval_genMat_det]; exact cell_unit _ _ (genA_00 O n) (genA_det_unit O n)
end Generic
section Loc
variable {R : Type} [CommRing R] [IsDomain R]
end Loc
section Primes
variable (O : Type) [CommRing O] [IsDomain O] (n : ℕ)
def evOne : MvPolynomial (Fin n × Fin n) O →ₐ[O] O := aeval (fun x : Fin n × Fin n => (1 : Matrix (Fin n) (Fin n) O) x.1 x.2)
end Primes
section Coeff
variable {O : Type} [CommRing O] {A : Type} [CommRing A] [Algebra O A] {r : ℕ}
def cAlg (O : Type) [CommRing O] (A : Type) [CommRing A] [Algebra O A] (σ : Type) : A →ₐ[O] MvPolynomial σ A :=
  IsScalarTower.toAlgHom O A (MvPolynomial σ A)
theorem mapC_unit {n : ℕ} (σ : Type) (g : Matrix (Fin n) (Fin n) A)
    (hg : IsUnit (aeval (fun x : Fin n × Fin n => g x.1 x.2) (genMat O n).det)) :
    IsUnit (aeval (fun x : Fin n × Fin n => (g.map (cAlg O A σ)) x.1 x.2) (genMat O n).det) := by
  rw [aeval_genMat_det] at hg ⊢
  have h : (g.map (cAlg O A σ)).det = cAlg O A σ g.det := (AlgHom.map_det _ _).symm
  rw [h]
  exact hg.map _
end Coeff
end Formalism.MainNotions.G.CountingStatementReduction
namespace Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.G
end Formalism.MainNotions.G.CountingStatementReduction
namespace Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G MvPolynomial
def subOps (K : Type) [Field K] {N r n : ℕ} (Lt : Letters (Fin N)) (S : Set (Fin N)) (φ : Fin n → Fin r) :
    GLOps n K (MvPolynomial (Fin N × Fin r) K) :=
  fun a b => glAct K Lt S (φ a) (φ b)
end Formalism.MainNotions.G.CountingStatementReduction
namespace Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.CovariantDegrees MvPolynomial Finset
section Rep
variable {K : Type} [Field K] {N r n : ℕ}
end Rep
section Abs
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
end Abs
end Formalism.MainNotions.G.CountingStatementReduction
namespace Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
section abs
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
end abs
section pol
variable {K : Type} [Field K] [CharZero K] {N r n : ℕ}
end pol
end Formalism.MainNotions.G.CountingStatementReduction
namespace Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial Finset
section Deg
variable {s r p : ℕ} (S : SegData s) (aTop : Fin s → ℕ) (b : SegBlock s r)
end Deg
structure HIFacts (C0 : ℝ) (X : flipOneThree.Inst) : Prop where
  m4 : 4 ≤ X.L.m
  s_le : 2 * X.s + 2 ≤ X.L.m
  p_ge : ((X.L.m : ℝ) + 1) ^ 2 ≤ (X.L.p : ℝ)
  a1 : (1 : ℝ) ≤ X.L.a
  La0 : 0 ≤ X.L.La C0
  La_lt : X.L.La C0 < ((X.L.m : ℝ) + 1) / 2
  b0 : 0 < X.L.b'
  b_lt : (X.L.p : ℝ) * X.L.b' < X.L.a
  bT_le : ∀ s ∈ X.L.TT, (X.L.bT s : ℝ) ≤ 5 / 2 * X.L.b'
  win_le : (X.L.a : ℝ) + X.L.a / (X.L.k * X.L.Y) + X.xa ≤ 2 * X.L.a
  win0 : 0 ≤ (X.L.a : ℝ) + X.L.a / (X.L.k * X.L.Y) + X.xa
end Formalism.MainNotions.G.CountingStatementReduction
namespace Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
section ExtAbs
variable {n : ℕ} {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
def lowIm (E : GLOps n K V) : Submodule K V :=
  ⨆ (a : Fin n) (b : Fin n) (_ : b < a), LinearMap.range (E a b)
def hwK (E : GLOps n K V) : Submodule K V :=
  ⨅ (a : Fin n) (b : Fin n) (_ : a < b), LinearMap.ker (E a b)
end ExtAbs
section ExtMain
variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
theorem wt_isCompl {n : ℕ} {E : GLOps n K V} (hE : IsGLRep E) (la : Fin n → ℤ) :
    IsCompl (weightSp E la) (⨆ (ν : Fin n → ℤ) (_ : ν ≠ la), weightSp E ν) := by
  refine ⟨weightSpace_independent E la, ?_⟩
  rw [codisjoint_iff, ← iSup_split_single]
  exact hE.2.2
def wtProj {n : ℕ} {E : GLOps n K V} (hE : IsGLRep E) (la : Fin n → ℤ) : Module.End K V :=
  (weightSp E la).subtype ∘ₗ Submodule.projectionOnto _ _ (wt_isCompl hE la)
end ExtMain
section ExtPoly
end ExtPoly
end Formalism.MainNotions.G.CountingStatementReduction
namespace Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
end Formalism.MainNotions.G.CountingStatementReduction
namespace Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Finset
section Bad
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ} {V : Type*}
  [AddCommGroup V] [Module O V] {be : V → V → KK O} {L L₁ : Submodule O V} {D D' κ : ℝ}
end Bad
section LemmaD
variable {s : ℕ} (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p r : ℕ) [NeZero r]
  (S : SegData s)
def blockForm (b : SegBlock s r) :
    MvPolynomial (BVar (2 * s + 1) r S.t) (KK O) → MvPolynomial (BVar (2 * s + 1) r S.t) (KK O) → KK O :=
  fun f g => ((specConst p S b : ℕ) : KK O) * fock f g
open Classical in

def segSub (aTop : Fin s → ℕ)
    (L₂ : SegBlock s r → Submodule O (MvPolynomial (BVar (2 * s + 1) r S.t) (KK O))) :
    Submodule O (SegVs O r s S.t) :=
  Submodule.pi Set.univ (fun b => if Kept p r S aTop b then L₂ b else ⊥)
end LemmaD
def meanBox (X : flipOneThree.Inst) (κ : (Fin X.s → ℕ) → ℕ → ℝ) : ℝ :=
  (∑ aTop ∈ Fintype.piFinset (fun _ : Fin X.s => X.winA), ∑ aPlus ∈ X.winA, κ aTop aPlus) /
    (X.winA.card : ℝ) ^ (X.s + 1)
def RemainingCountingStatement (C0 CYb Cde Ck CD Cb CE1 CE2 Cc C : ℝ) (X : flipOneThree.Inst) : Prop :=
  flipOneThree.HI C0 CYb Cde Ck CD Cb Cc X → C * (((X.S C0 CE1 CE2).t : ℝ) + 1) * X.N₁ < X.L.Y →
    ∃ κ : (Fin X.s → ℕ) → ℕ → ℝ,
      (∀ aTop ∈ Fintype.piFinset (fun _ : Fin X.s => X.winA), ∀ aPlus ∈ X.winA, 0 ≤ κ aTop aPlus ∧
        ∃ L₂ : SegBlock X.s X.r → Submodule X.O (MvPolynomial (BVar (2 * X.s + 1) X.r (X.S C0 CE1 CE2).t) (KK X.O)),
          (∀ b, Kept X.p X.r (X.S C0 CE1 CE2) aTop b →
            GoodSub X.p (blockForm X.O X.p X.r (X.S C0 CE1 CE2) b)
              (blockLat X.O X.p X.r (X.S C0 CE1 CE2) aTop aPlus X.m b) (L₂ b)
              (depthD C X.p X.L.a X.Nt X.N₁ X.r X.L.Y)) ∧
          (1 - κ aTop aPlus) *
              (Module.finrank X.O (segLat X.O X.p X.r (X.S C0 CE1 CE2) aTop aPlus X.m) : ℝ) ≤
            (Module.finrank X.O (segSub X.O X.p X.r (X.S C0 CE1 CE2) aTop L₂) : ℝ)) ∧
      meanBox X κ ≤ C * (((X.S C0 CE1 CE2).t : ℝ) + 1) * X.N₁ / X.L.Y
def AdmNoK (D : Formalism.BasicNotions.D7) (C0 CYb Cde Ck CD Cb CE1 CE2 Ckap Cc Cs : ℝ) (X : flipOneThree.Inst) : Prop :=
  adm1 D C0 CYb Cde Ck CD Cb CE1 CE2 Cc X ∧ adm2 D X ∧ adm3 D C0 CYb Cde Ck CD Cb CE1 CE2 Cc X ∧ adm8 D X ∧
    adm9 D C0 CYb Cde Ck CD Cb CE1 CE2 Ckap Cc Cs X ∧ adm10 D C0 CYb Cde Ck CD Cb CE1 CE2 Cc X ∧
    adm11 D C0 CYb Cde Ck CD Cb CE1 CE2 Cc X
def BlockFormRemaining (D : Formalism.BasicNotions.D7) (C0 CYb Cde Ck CD Cb CE1 CE2 Ckap Cc Cs C : ℝ) : Prop :=
  ∀ X : flipOneThree.Inst, AdmNoK D C0 CYb Cde Ck CD Cb CE1 CE2 Ckap Cc Cs X → RemainingCountingStatement C0 CYb Cde Ck CD Cb CE1 CE2 Cc C X
def BlockFormRemainingUniform (D : Formalism.BasicNotions.D7) : Prop :=
  TransportedAlt fun C0 CYb Cde Ck CD Cb CE1 CE2 Cc => ∀ Ckap Cs : ℝ, ∃ C : ℝ, 0 < C ∧
    BlockFormRemaining D C0 CYb Cde Ck CD Cb CE1 CE2 Ckap Cc Cs C
def RemainingCountingBound : Prop :=
  TransportedAlt fun C0 CYb Cde Ck CD Cb CE1 CE2 Cc => ∃ C : ℝ, 0 < C ∧ ∀ X : flipOneThree.Inst, RemainingCountingStatement C0 CYb Cde Ck CD Cb CE1 CE2 Cc C X
end Formalism.MainNotions.G.CountingStatementReduction
namespace Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Finset
section Kept
variable {s r : ℕ}
theorem rk_coarseA_le (p : ℕ) (S : SegData s) (b : SegBlock s r) (i : Fin s) : coarseA p S b i ≤ S.bTop i :=
  (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
theorem rk_coarseC_le (p : ℕ) (S : SegData s) (aTop : Fin s → ℕ) (b : SegBlock s r) (i : Fin s) :
    coarseC p S aTop b i ≤ aTop i :=
  (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
theorem rk_cap_le (p : ℕ) (S : SegData s) (b : SegBlock s r) (l : ℕ) :
    cap p S b l ≤ S.A0 p + ∑ i : Fin s, (S.bTop i : ℤ) := by
  unfold cap
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  have h1 : (coarseA p S b i : ℤ) ≤ (S.bTop i : ℤ) := by exact_mod_cast rk_coarseA_le p S b i
  have h2 : (0 : ℤ) ≤ (oEff S b i : ℤ) := Int.natCast_nonneg _
  have h3 : (0 : ℤ) ≤ (S.bTop i : ℤ) := Int.natCast_nonneg _
  split_ifs <;> omega
theorem kept_finite (p r : ℕ) (S : SegData s) (aTop : Fin s → ℕ) : {b : SegBlock s r | Kept p r S aTop b}.Finite := by
  classical
  set M : ℝ := ((S.A0 p + ∑ i : Fin s, (S.bTop i : ℤ) : ℤ) : ℝ) +
    (S.La / (r + 1) + 4 / (p : ℝ) ^ 2) * ∑ i, 2 * (S.a : ℝ) / (S.P p i : ℝ) + S.La * (S.bPlus : ℝ) / (r + 1) with hM
  let f : SegBlock s r → (Fin s → Fin (r + 1) → ℕ) × (Fin s → Fin (r + 1) → ℕ) × (Fin s → ℕ) × (Fin s → ℕ) ×
      (Fin s → ℕ) × ℕ := fun b => (b.rz, b.ry, b.o, b.w, b.sg, b.oPlus)
  have hf : Function.Injective f := by
    rintro ⟨a1, a2, a3, a4, a5, a6⟩ ⟨b1, b2, b3, b4, b5, b6⟩ h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    subst h1 h2 h3 h4 h5 h6
    rfl
  have hD : {g : Fin s → Fin (r + 1) → ℕ | ∀ i, g i ∈ {h : Fin (r + 1) → ℕ | ∀ c, h c ∈ Set.Iio (S.P p i)}}.Finite :=
    Set.Finite.pi' fun i => Set.Finite.pi' fun _ => Set.finite_Iio _
  have hB : {g : Fin s → ℕ | ∀ i, g i ∈ Set.Iic (S.bTop i)}.Finite := Set.Finite.pi' fun i => Set.finite_Iic _
  have hA : {g : Fin s → ℕ | ∀ i, g i ∈ Set.Iic (aTop i)}.Finite := Set.Finite.pi' fun i => Set.finite_Iic _
  have hfin := (hD.prod (hD.prod (hB.prod (hB.prod (hA.prod (Set.finite_Iic ⌊M⌋₊)))))).preimage (hf.injOn)
  refine hfin.subset ?_
  intro b hb
  obtain ⟨⟨hd, -, -⟩, hU, hS, hO⟩ := hb
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_Iio, Set.mem_Iic, f]
  refine ⟨fun i c => (hd i c).1, fun i c => (hd i c).2, fun i => ?_, fun i => ?_, fun i => ?_, ?_⟩
  · rcases Nat.lt_or_ge (i : ℕ) S.sigma with h | h
    · rw [(hS i h).1]; exact Nat.zero_le _
    · exact (hU i h).1.trans (rk_coarseA_le p S b i)
  · rcases Nat.lt_or_ge (i : ℕ) S.sigma with h | h
    · exact (hS i h).2.1.trans (rk_coarseA_le p S b i)
    · rw [(hU i h).2.2.1]; exact Nat.zero_le _
  · rcases Nat.lt_or_ge (i : ℕ) S.sigma with h | h
    · exact (hS i h).2.2.1.trans (rk_coarseC_le p S aTop b i)
    · rw [(hU i h).2.2.2]; exact Nat.zero_le _
  · apply Nat.le_floor
    refine hO.trans ?_
    unfold Oplus
    rw [hM]
    have : ((cap p S b s : ℤ) : ℝ) ≤ ((S.A0 p + ∑ i : Fin s, (S.bTop i : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast rk_cap_le p S b s
    linarith
end Kept
section RankPi
variable {O : Type} [CommRing O] [IsDomain O]
end RankPi
section SegRank
variable {s : ℕ} (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p r : ℕ) [NeZero r]
  (S : SegData s)
def keptSet (aTop : Fin s → ℕ) : Finset (SegBlock s r) := (kept_finite p r S aTop).toFinset
theorem mem_keptSet (aTop : Fin s → ℕ) (b : SegBlock s r) : b ∈ keptSet p r S aTop ↔ Kept p r S aTop b := by
  unfold keptSet
  rw [Set.Finite.mem_toFinset]
  rfl
theorem mem_segSub (aTop : Fin s → ℕ)
    (L₂ : SegBlock s r → Submodule O (MvPolynomial (BVar (2 * s + 1) r S.t) (KK O))) (x : SegVs O r s S.t) :
    x ∈ segSub O p r S aTop L₂ ↔ (∀ b, Kept p r S aTop b → x b ∈ L₂ b) ∧ ∀ b, ¬ Kept p r S aTop b → x b = 0 := by
  classical
  unfold segSub
  rw [Submodule.mem_pi]
  constructor
  · intro h
    refine ⟨fun b hk => ?_, fun b hk => ?_⟩
    · have := h b (Set.mem_univ _)
      simpa only [if_pos hk] using this
    · have := h b (Set.mem_univ _)
      simp only [if_neg hk] at this
      exact (Submodule.mem_bot O).1 this
  · rintro ⟨h1, h2⟩ b -
    by_cases hk : Kept p r S aTop b
    · simp only [if_pos hk]; exact h1 b hk
    · simp only [if_neg hk]; rw [h2 b hk]; exact Submodule.zero_mem _
def segSubMap (aTop : Fin s → ℕ)
    (L₂ : SegBlock s r → Submodule O (MvPolynomial (BVar (2 * s + 1) r S.t) (KK O))) :
    segSub O p r S aTop L₂ →ₗ[O] (∀ b : keptSet p r S aTop, L₂ b.1) where
  toFun := fun x b => ⟨x.1 b.1, ((mem_segSub O p r S aTop L₂ x.1).1 x.2).1 b.1 ((mem_keptSet p r S aTop b.1).1 b.2)⟩
  map_add' := fun x y => by funext b; apply Subtype.ext; rfl
  map_smul' := fun c x => by funext b; apply Subtype.ext; rfl
open Classical in

def segSubEquiv (aTop : Fin s → ℕ)
    (L₂ : SegBlock s r → Submodule O (MvPolynomial (BVar (2 * s + 1) r S.t) (KK O))) :
    segSub O p r S aTop L₂ ≃ₗ[O] (∀ b : keptSet p r S aTop, L₂ b.1) :=
  LinearEquiv.ofBijective (segSubMap O p r S aTop L₂)
    ⟨by
      intro x y hxy
      apply Subtype.ext
      funext b
      by_cases hk : Kept p r S aTop b
      · have := congrFun hxy ⟨b, (mem_keptSet p r S aTop b).2 hk⟩
        exact congrArg Subtype.val this
      · rw [((mem_segSub O p r S aTop L₂ x.1).1 x.2).2 b hk, ((mem_segSub O p r S aTop L₂ y.1).1 y.2).2 b hk],
     by
      intro y
      refine ⟨⟨fun b => if hk : Kept p r S aTop b then
        ((y ⟨b, (mem_keptSet p r S aTop b).2 hk⟩ : L₂ b) : MvPolynomial (BVar (2 * s + 1) r S.t) (KK O)) else 0, ?_⟩, ?_⟩
      · rw [mem_segSub]
        refine ⟨fun b hk => ?_, fun b hk => ?_⟩
        · simp only [dif_pos hk]
          exact (y ⟨b, (mem_keptSet p r S aTop b).2 hk⟩).2
        · simp only [dif_neg hk]
      · funext b
        apply Subtype.ext
        show (if hk : Kept p r S aTop b.1 then
          ((y ⟨b.1, (mem_keptSet p r S aTop b.1).2 hk⟩ : L₂ b.1) : MvPolynomial (BVar (2 * s + 1) r S.t) (KK O)) else 0) = _
        rw [dif_pos ((mem_keptSet p r S aTop b.1).1 b.2)]⟩
end SegRank
def shareB (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst) (g : (Fin X.s → ℕ) → ℕ → SegBlock X.s X.r → ℕ)
    (aTop : Fin X.s → ℕ) (aPlus : ℕ) : ℝ :=
  ((∑ b ∈ keptSet X.p X.r (X.S C0 CE1 CE2) aTop, g aTop aPlus b : ℕ) : ℝ) /
    ((∑ b ∈ keptSet X.p X.r (X.S C0 CE1 CE2) aTop,
      Module.finrank X.O (blockLat X.O X.p X.r (X.S C0 CE1 CE2) aTop aPlus X.m b) : ℕ) : ℝ)
def BlockFormSegmentRemaining (C0 CYb Cde Ck CD Cb CE1 CE2 Cc C : ℝ) (X : flipOneThree.Inst) : Prop :=
  flipOneThree.HI C0 CYb Cde Ck CD Cb Cc X → C * (((X.S C0 CE1 CE2).t : ℝ) + 1) * X.N₁ < X.L.Y →
    ∃ g : (Fin X.s → ℕ) → ℕ → SegBlock X.s X.r → ℕ,
      (∀ aTop ∈ Fintype.piFinset (fun _ : Fin X.s => X.winA), ∀ aPlus ∈ X.winA,
        ∀ b, Kept X.p X.r (X.S C0 CE1 CE2) aTop b →
          ∃ L₂ : Submodule X.O (MvPolynomial (BVar (2 * X.s + 1) X.r (X.S C0 CE1 CE2).t) (KK X.O)),
            GoodSub X.p (blockForm X.O X.p X.r (X.S C0 CE1 CE2) b)
              (blockLat X.O X.p X.r (X.S C0 CE1 CE2) aTop aPlus X.m b) L₂
              (depthD C X.p X.L.a X.Nt X.N₁ X.r X.L.Y) ∧
            Module.finrank X.O (blockLat X.O X.p X.r (X.S C0 CE1 CE2) aTop aPlus X.m b) ≤
              Module.finrank X.O L₂ + g aTop aPlus b) ∧
      meanBox X (shareB C0 CE1 CE2 X g) ≤ C * (((X.S C0 CE1 CE2).t : ℝ) + 1) * X.N₁ / X.L.Y
end Formalism.MainNotions.G.CountingStatementReduction
namespace Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Finset
section Realise
variable {n' : ℕ}
open Classical in

def realW (TT : Finset (Fin n')) (j : Fin (numSeg TT)) (a0 : ℕ) (aTop : Fin (segS TT j) → ℕ) (aPlus : ℕ) :
    Fin n' → ℕ :=
  fun s => if h : ∃ i, segPos TT j i = s then aTop h.choose else if s = segNext TT j then aPlus else a0
end Realise
section Concrete
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)
abbrev DCl (X : flipOneThree.Inst) := (Fin X.s → Fin (X.r + 1) → ℕ) × (Fin X.s → Fin (X.r + 1) → ℕ)
def digSet : Finset (Fin X.s → Fin (X.r + 1) → ℕ) :=
  Fintype.piFinset fun i => Fintype.piFinset fun _ : Fin (X.r + 1) => Finset.range ((X.S C0 CE1 CE2).P X.p i)
def clSet : Finset (DCl X) := digSet C0 CE1 CE2 X ×ˢ digSet C0 CE1 CE2 X
def Compat (dl : DCl X) (aTop : Fin X.s → ℕ) : Prop :=
  DigitsOK X.p (X.S C0 CE1 CE2) aTop (Formalism.MainNotions.ColumnSystems.digitBlock dl.1 dl.2)
def mCl (dl : DCl X) (aTop : Fin X.s → ℕ) : ℕ :=
  Formalism.MainNotions.ColumnSystems.dimMM (X.L.m + 1) ((X.S C0 CE1 CE2).A0 X.L.p)
            (fun i => coarseA X.L.p (X.S C0 CE1 CE2) (Formalism.MainNotions.ColumnSystems.digitBlock dl.1 dl.2) i)
            (fun i => coarseC X.L.p (X.S C0 CE1 CE2) aTop (Formalism.MainNotions.ColumnSystems.digitBlock dl.1 dl.2) i) *
    Formalism.MainNotions.ColumnSystems.symDim (X.L.m + 1) ((X.S C0 CE1 CE2).bPlus : ℤ)
open Classical in

def keptSum (f : SegBlock X.s X.r → ℕ) (aTop : Fin X.s → ℕ) : ℕ :=
  ∑ᶠ b : SegBlock X.s X.r, if Kept X.p X.r (X.S C0 CE1 CE2) aTop b then f b else 0
open Classical in

def clSum (f : SegBlock X.s X.r → ℕ) (aTop : Fin X.s → ℕ) (dl : DCl X) : ℕ :=
  ∑ᶠ b : SegBlock X.s X.r,
    if Kept X.p X.r (X.S C0 CE1 CE2) aTop b ∧ b.rz = dl.1 ∧ b.ry = dl.2 then f b else 0
abbrev bRank (aTop : Fin X.s → ℕ) (aPlus : ℕ) (b : SegBlock X.s X.r) : ℕ :=
  blockRank X.O X.p X.r (X.S C0 CE1 CE2) aTop aPlus X.m b
def box : Finset ((Fin X.s → ℕ) × ℕ) := Fintype.piFinset (fun _ : Fin X.s => X.winA) ×ˢ X.winA
variable {C0 CE1 CE2 X}
variable (C0 CE1 CE2 X)
open Classical in

def MCl (aTop : Fin X.s → ℕ) : ℝ :=
  ∑ dl ∈ (clSet C0 CE1 CE2 X).filter (fun dl => Compat C0 CE1 CE2 X dl aTop), (mCl C0 CE1 CE2 X dl aTop : ℝ)
open Classical in

def DigitClassDimensionComparison (g : (Fin X.s → ℕ) → ℕ → SegBlock X.s X.r → ℕ) (ε : ℝ) : Prop :=
  ∀ dl ∈ clSet C0 CE1 CE2 X,
    ∑ a ∈ (box X).filter (fun a => Compat C0 CE1 CE2 X dl a.1), (clSum C0 CE1 CE2 X (g a.1 a.2) a.1 dl : ℝ) ≤
      ε * ∑ a ∈ (box X).filter (fun a => Compat C0 CE1 CE2 X dl a.1), (mCl C0 CE1 CE2 X dl a.1 : ℝ)
def RestFlat (K : ℝ) : Prop :=
  ∀ aTop ∈ Fintype.piFinset (fun _ : Fin X.s => X.winA), ∀ aTop' ∈ Fintype.piFinset (fun _ : Fin X.s => X.winA),
    MCl C0 CE1 CE2 X aTop ≤ K * MCl C0 CE1 CE2 X aTop'
variable {C0 CE1 CE2 X}
end Concrete
def RestRk (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst) : Prop :=
  ∀ aTop ∈ Fintype.piFinset (fun _ : Fin X.s => X.winA), ∀ aPlus ∈ X.winA,
    ∀ b, Kept X.p X.r (X.S C0 CE1 CE2) aTop b →
      Module.finrank X.O (blockLat X.O X.p X.r (X.S C0 CE1 CE2) aTop aPlus X.m b) =
        blockRank X.O X.p X.r (X.S C0 CE1 CE2) aTop aPlus X.m b
def ScaledSegmentRemaining (C0 CYb Cde Ck CD Cb CE1 CE2 Cc C : ℝ) (X : flipOneThree.Inst) : Prop :=
  flipOneThree.HI C0 CYb Cde Ck CD Cb Cc X → C * (((X.S C0 CE1 CE2).t : ℝ) + 1) * X.N₁ < X.L.Y →
    ∃ (g : (Fin X.s → ℕ) → ℕ → SegBlock X.s X.r → ℕ) (ε K : ℝ), 0 ≤ ε ∧ 0 ≤ K ∧
      2 * ε * K ≤ C * (((X.S C0 CE1 CE2).t : ℝ) + 1) * X.N₁ / X.L.Y ∧
      (∀ aTop ∈ Fintype.piFinset (fun _ : Fin X.s => X.winA), ∀ aPlus ∈ X.winA,
        ∀ b, Kept X.p X.r (X.S C0 CE1 CE2) aTop b →
          ∃ L₂ : Submodule X.O (MvPolynomial (BVar (2 * X.s + 1) X.r (X.S C0 CE1 CE2).t) (KK X.O)),
            GoodSub X.p (blockForm X.O X.p X.r (X.S C0 CE1 CE2) b)
              (blockLat X.O X.p X.r (X.S C0 CE1 CE2) aTop aPlus X.m b) L₂
              (depthD C X.p X.L.a X.Nt X.N₁ X.r X.L.Y) ∧
            Module.finrank X.O (blockLat X.O X.p X.r (X.S C0 CE1 CE2) aTop aPlus X.m b) ≤
              Module.finrank X.O L₂ + g aTop aPlus b) ∧
      DigitClassDimensionComparison C0 CE1 CE2 X g ε ∧ RestFlat C0 CE1 CE2 X K
end Formalism.MainNotions.G.CountingStatementReduction
namespace Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Finset
section Digits
def Ev (k n : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k => range (n + 1)).filter (fun e => ∑ c, e c = n)
end Digits
section Flat
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)
open Classical in

def fA (i : Fin X.s) (ρ : Fin (X.r + 1) → ℕ) : ℕ :=
  if (∑ c, ρ c ≤ (X.S C0 CE1 CE2).bTop i ∧ (X.S C0 CE1 CE2).P X.p i ∣ (X.S C0 CE1 CE2).bTop i - ∑ c, ρ c) then
    Formalism.MainNotions.ColumnSystems.symDim (X.r + 1) ((((X.S C0 CE1 CE2).bTop i - ∑ c, ρ c) / (X.S C0 CE1 CE2).P X.p i : ℕ) : ℤ) else 0
open Classical in

def fC (i : Fin X.s) (a : ℕ) (ρ : Fin (X.r + 1) → ℕ) : ℕ :=
  if (∑ c, ρ c ≤ a ∧ (X.S C0 CE1 CE2).P X.p i ∣ a - ∑ c, ρ c) then
    Formalism.MainNotions.ColumnSystems.symDim (X.r + 1) (((a - ∑ c, ρ c) / (X.S C0 CE1 CE2).P X.p i : ℕ) : ℤ) else 0
def cstM : ℕ :=
  Formalism.MainNotions.ColumnSystems.symDim (X.r + 1) ((X.S C0 CE1 CE2).A0 X.p) * Formalism.MainNotions.ColumnSystems.symDim (X.r + 1) ((X.S C0 CE1 CE2).bPlus : ℤ) *
    ∏ i : Fin X.s, ∑ ρ ∈ Fintype.piFinset (fun _ : Fin (X.r + 1) => range ((X.S C0 CE1 CE2).P X.p i)),
      fA C0 CE1 CE2 X i ρ
variable {C0 CE1 CE2 X}
end Flat
def SegmentWeightedCountingBound (C0 CYb Cde Ck CD Cb CE1 CE2 Cc C : ℝ) (X : flipOneThree.Inst) : Prop :=
  flipOneThree.HI C0 CYb Cde Ck CD Cb Cc X → C * (((X.S C0 CE1 CE2).t : ℝ) + 1) * X.N₁ < X.L.Y →
    ∃ (g : (Fin X.s → ℕ) → ℕ → SegBlock X.s X.r → ℕ) (ε : ℝ), 0 ≤ ε ∧
      2 * ε * Real.exp 3 ≤ C * (((X.S C0 CE1 CE2).t : ℝ) + 1) * X.N₁ / X.L.Y ∧
      (∀ aTop ∈ Fintype.piFinset (fun _ : Fin X.s => X.winA), ∀ aPlus ∈ X.winA,
        ∀ b, Kept X.p X.r (X.S C0 CE1 CE2) aTop b →
          ∃ L₂ : Submodule X.O (MvPolynomial (BVar (2 * X.s + 1) X.r (X.S C0 CE1 CE2).t) (KK X.O)),
            GoodSub X.p (blockForm X.O X.p X.r (X.S C0 CE1 CE2) b)
              (blockLat X.O X.p X.r (X.S C0 CE1 CE2) aTop aPlus X.m b) L₂
              (depthD C X.p X.L.a X.Nt X.N₁ X.r X.L.Y) ∧
            Module.finrank X.O (blockLat X.O X.p X.r (X.S C0 CE1 CE2) aTop aPlus X.m b) ≤
              Module.finrank X.O L₂ + g aTop aPlus b) ∧
      DigitClassDimensionComparison C0 CE1 CE2 X g ε
end Formalism.MainNotions.G.CountingStatementReduction
namespace Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
section RankSpan
variable {O : Type} [CommRing O] [IsDomain O] {V : Type} [AddCommGroup V] [Module O V] [Module (KK O) V]
  [IsScalarTower O (KK O) V]
theorem span_denominator (M : Submodule O V) (y : V) (hy : y ∈ Submodule.span (KK O) (M : Set V)) :
    ∃ s : O, s ≠ 0 ∧ s • y ∈ M := by
  first | exact Bl.general_b_fact_left_bis_form.goal1 .. | (apply Bl.general_b_fact_left_bis_form.goal1 <;> assumption) | (intros; apply Bl.general_b_fact_left_bis_form.goal1 <;> assumption) | (apply @Bl.general_b_fact_left_bis_form.goal1 <;> assumption) | (intros; apply @Bl.general_b_fact_left_bis_form.goal1 <;> assumption) | (apply @Bl.general_b_fact_left_bis_form.goal1 <;> first | assumption | infer_instance)
def toSpan (M : Submodule O V) : M →ₗ[O] (Submodule.span (KK O) (M : Set V)) where
  toFun x := ⟨x.1, Submodule.subset_span x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
instance toSpan_loc (M : Submodule O V) : IsLocalizedModule (nonZeroDivisors O) (toSpan M) := by
  refine IsLocalizedModule.mk ?_ ?_ ?_
  · intro x
    have hx0 : (x : O) ≠ 0 := nonZeroDivisors.ne_zero x.2
    have hxK : algebraMap O (KK O) x ≠ 0 :=
      (map_ne_zero_iff (algebraMap O (KK O)) (IsFractionRing.injective O (KK O))).2 hx0
    rw [Module.End.isUnit_iff]
    constructor
    · intro y z hyz
      simp only [Module.algebraMap_end_apply] at hyz
      rw [← algebraMap_smul (KK O) (x : O) y, ← algebraMap_smul (KK O) (x : O) z] at hyz
      exact smul_right_injective _ hxK hyz
    · intro y
      refine ⟨(algebraMap O (KK O) x)⁻¹ • y, ?_⟩
      simp only [Module.algebraMap_end_apply]
      rw [← algebraMap_smul (KK O) (x : O), smul_smul, mul_inv_cancel₀ hxK, one_smul]
  · intro y
    obtain ⟨s, hs, hsy⟩ := span_denominator M y.1 y.2
    exact ⟨(⟨s • y.1, hsy⟩, ⟨s, mem_nonZeroDivisors_of_ne_zero hs⟩), rfl⟩
  · intro x₁ x₂ h
    refine ⟨1, ?_⟩
    have : x₁ = x₂ := Subtype.ext (congrArg (fun z : Submodule.span (KK O) (M : Set V) => (z : V)) h)
    rw [this]
end RankSpan
section Absorb
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ}
end Absorb
section FinDim
variable {O : Type} [CommRing O] [IsDomain O] {N r : ℕ}
def degBound (D : BlockData N) : ℕ :=
  (∑ i, D.LL.deg (D.letterAt (D.T.pos i)) * 2) + D.B * 2 + (∑ i, D.T.z i) + D.zPlus + (∑ a, D.LL.deg a) + D.B
end FinDim
end Formalism.MainNotions.G.CountingStatementReduction
namespace Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Finset
def DigitClassRemaining (D : Formalism.BasicNotions.D7) (C0 CYb Cde Ck CD Cb CE1 CE2 Ckap Cc Cs C : ℝ) : Prop :=
  ∀ X : flipOneThree.Inst, AdmNoK D C0 CYb Cde Ck CD Cb CE1 CE2 Ckap Cc Cs X →
    SegmentWeightedCountingBound C0 CYb Cde Ck CD Cb CE1 CE2 Cc C X
def DigitClassRemainingUniform (D : Formalism.BasicNotions.D7) : Prop :=
  TransportedAlt fun C0 CYb Cde Ck CD Cb CE1 CE2 Cc => ∀ Ckap Cs : ℝ, ∃ C : ℝ, 1 ≤ C ∧
    DigitClassRemaining D C0 CYb Cde Ck CD Cb CE1 CE2 Ckap Cc Cs C
end Formalism.MainNotions.G.CountingStatementReduction
end


