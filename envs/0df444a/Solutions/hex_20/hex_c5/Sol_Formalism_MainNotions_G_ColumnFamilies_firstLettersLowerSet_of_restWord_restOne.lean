-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.firstLettersLowerSet_of_restWord_restOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:11:12.617503+00:00
-- url     : https://prove2.me/submissions/c478a4dc-5d36-4ed4-aa7f-123fd78dd084

import Definitions.hex_61.hex_c1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_RestSplit
import Definitions.hex_3c.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_TorusComponentMemDominatedWeightPolynomials
import Theorems.hex_2f.hex_db.Thm_Formalism_MainNotions_G_ColumnFamilies_restFwd
import Theorems.hex_71.hex_f8.Thm_Formalism_MainNotions_G_ColumnFamilies_restAct
import Theorems.hex_9a.hex_31.Thm_Formalism_MainNotions_G_ColumnFamilies_monomialWeight_eq_letterWeight
import Theorems.hex_8d.hex_48.Thm_Formalism_MainNotions_G_ColumnFamilies_dominanceOrder_iff
import Theorems.hex_ef.hex_98.Thm_Formalism_MainNotions_G_ColumnFamilies_standardWord_monomial_weight_dominated
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_40.hex_5b.Thm_Formalism_MainNotions_G_ColumnFamilies_iv_inj
import Theorems.hex_4f.hex_41.Thm_Formalism_MainNotions_G_ColumnFamilies_rename_Psi
import Theorems.hex_0d.hex_5e.Thm_Formalism_MainNotions_G_ColumnFamilies_restPathFrom
import Theorems.hex_48.hex_d9.Thm_Formalism_MainNotions_G_ColumnFamilies_restPathTo
import Theorems.hex_39.hex_c6.Thm_Formalism_MainNotions_G_ColumnFamilies_restPol
import Theorems.hex_6b.hex_f1.Thm_Formalism_MainNotions_G_ColumnFamilies_restPsi
import Theorems.hex_fd.hex_64.Thm_Formalism_MainNotions_G_ColumnFamilies_restStd
import Theorems.hex_48.hex_c9.Thm_Formalism_MainNotions_G_GLWeightTheory_binomial_stable_contains_components
import Theorems.hex_a7.hex_1f.Thm_Formalism_MainNotions_G_GLWeightTheory_generic_monomials_specialise
import Theorems.hex_b8.hex_ad.Thm_Formalism_MainNotions_G_GLWeightTheory_generic_translate_weights_mem
import Theorems.hex_ae.hex_cb.Thm_Formalism_MainNotions_G_GLWeightTheory_matrixSubst_C
import Theorems.hex_7a.hex_1f.Thm_Formalism_MainNotions_G_GLWeightTheory_torus_acts_through_weight
import Theorems.hex_fe.hex_80.Thm_Formalism_MainNotions_G_GLWeightTheory_transvectionExpansion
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hW : RestWord) (hO : RestOne) : Formalism.MainNotions.CovariantDegrees.FirstLettersLowerSet D := by
  classical
  intro F _ N n LL B i pi hpi G hG
  have hLow : LowerC pi := fun μ hμ ν hν hd => hpi.2 μ hμ ν hν ((dominanceOrder_iff ν μ).2 hd)
  constructor
  · intro hGs mu hmu hdom
    have key := restFwd F (Fin N) LL n {j : Fin N | j.val < i.val} (fun mu => ∃ ν ∈ pi, DomLE mu ν) G ?_ mu hmu
    · obtain ⟨ν, hν, hd⟩ := key
      exact hpi.2 ν hν mu hdom hd
    · intro k1 _ φ g0 g0inv hg
      refine Submodule.span_induction
        (p := fun x _ => ∀ m ∈ (matrixSubst LL {j : Fin N | j.val < i.val} φ g0inv g0 x).support,
          ∃ ν ∈ pi, DomLE (wtS LL {j : Fin N | j.val < i.val} m) ν) ?_ ?_ ?_ ?_ hGs
      · rintro x ⟨P, I, hI, hPi, rfl⟩ m hm
        exact ⟨P.mu i, hPi, standardWord_monomial_weight_dominated hW F i P I hI k1 φ g0 g0inv hg m hm⟩
      · intro m hm
        simp at hm
      · intro x y _ _ hx hy m hm
        rw [map_add] at hm
        rcases Finset.mem_union.1 (MvPolynomial.support_add hm) with h1 | h1
        · exact hx m h1
        · exact hy m h1
      · intro c x _ hx m hm
        rw [MvPolynomial.smul_eq_C_mul, map_mul, matrixSubst_C, ← MvPolynomial.smul_eq_C_mul] at hm
        exact hx m (MvPolynomial.support_smul hm)
  · intro H
    have hGood : GoodC F (isV LL) i.val pi (rename (iv N n) G) := by
      intro e he hanti
      rw [← restAct F (Formalism.InvariantFactorPaths.GelfandTsetlinBases.GenField F n) N n i.val LL (algebraMap F (Formalism.InvariantFactorPaths.GelfandTsetlinBases.GenField F n))
        (Formalism.InvariantFactorPaths.GelfandTsetlinBases.genMat F n) (Formalism.InvariantFactorPaths.GelfandTsetlinBases.genMat F n)⁻¹ G,
        MvPolynomial.support_rename_of_injective (iv_inj N n)] at he
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 he
      rw [monomialWeight_eq_letterWeight] at hanti ⊢
      have hm' := generic_monomials_specialise F (Fin N) LL n {j : Fin N | j.val < i.val} (Formalism.InvariantFactorPaths.GelfandTsetlinBases.GenField F n)
        (algebraMap F (Formalism.InvariantFactorPaths.GelfandTsetlinBases.GenField F n)) (Formalism.InvariantFactorPaths.GelfandTsetlinBases.genMat F n)⁻¹ (Formalism.InvariantFactorPaths.GelfandTsetlinBases.genMat F n)
        (Matrix.nonsing_inv_mul _ Formalism.InvariantFactorPaths.GelfandTsetlinBases.GS.genMat_isUnit) G hm
      exact H _ (generic_translate_weights_mem LL _ transvectionExpansion torus_acts_through_weight binomial_stable_contains_components G m hm') hanti
    have hmem : rename (iv N n) G ∈ Formalism.InvariantFactorPaths.GelfandTsetlinBases.polB F n N (Bn B) := by
      rw [← restPol F n N B]
      exact Submodule.mem_map_of_mem hG
    have h1 := hO F n N i.val (isV LL) (Bn B) pi (rename (iv N n) G) hLow (Nat.lt_succ_iff.1 i.2) hmem hGood
    set f : MvPolynomial (Fin N × Fin n) F →ₗ[F] MvPolynomial (ℕ × Fin n) F :=
      (rename (iv N n) : MvPolynomial (Fin N × Fin n) F →ₐ[F] MvPolynomial (ℕ × Fin n) F).toLinearMap with hf
    have hinj : Function.Injective f := rename_injective _ (iv_inj N n)
    set T : Set (MvPolynomial (Fin N × Fin n) F) := {H | ∃ P : PPath n N LL B, ∃ I : ℤ → Finset (Fin n),
      IsSt P.mu I ∧ P.mu i ∈ pi ∧ H = Psi F P.mu I} with hT
    have hle : Submodule.span F (Formalism.InvariantFactorPaths.GelfandTsetlinBases.psiFam F n N (isV LL) (Bn B) '' {x | x.1.1 i.val ∈ pi}) ≤
        (Submodule.span F T).map f := by
      rw [Submodule.span_le]
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, rfl⟩ := (e17 restPathTo restPathFrom restStd n N LL B).surjective y
      refine ⟨Psi F x.1.1.mu x.1.2, Submodule.subset_span ⟨x.1.1, x.1.2, x.2, ?_, rfl⟩,
        rename_Psi restPathTo restPathFrom restStd restPsi F x⟩
      have hy' : ext x.1.1.mu i.val ∈ pi := hy
      rwa [ext_val] at hy'
    obtain ⟨G', hG', hGG⟩ := hle h1
    rw [← hinj hGG]
    exact hG'
end Formalism.MainNotions.G.ColumnFamilies
