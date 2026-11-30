-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.d_step1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:45:21.583072+00:00
-- url     : https://prove2.me/submissions/a5f02098-b91f-490b-a88c-685a4fc5308a

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Theorems.hex_c2.hex_1c.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_HInd
import Theorems.hex_bb.hex_3d.Thm_Formalism_MainNotions_LatticeGluingRadicals_lemma_two_exists_lifts
import Theorems.hex_ca.hex_1c.Thm_Formalism_MainNotions_LatticeGluingRadicals_double_span_is_compl_orth
import Theorems.hex_0f.hex_b9.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_normals_gen
import Theorems.hex_09.hex_a4.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_int_of_local
import Theorems.hex_50.hex_9c.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_NN_int
import Theorems.hex_d6.hex_67.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_NN_transfer
import Theorems.hex_f7.hex_17.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_sg_comp
import Theorems.hex_22.hex_da.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_step1_NN
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E}
variable {F : LFlag S r T} {F' : LFlag S r T'} {Λ : Submodule (𝓞 E) S.V} {g : ℕ}
variable {F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (H' : d_TermHyp Λ g F F') (H'' : d_TermHyp Λ g F F'')
    (hp : IsPair Λ F F' F'' β g) (hA3' : Hp Λ F F' = Th Λ F F' F'' β)
    (hA3'' : Hp Λ F F'' = Th'' Λ F F' F'' β) {a b c d : E}
    (G1 : ∀ y1 ∈ Ylift Λ F F', ∀ y2 ∈ Ylift Λ F F'', ∀ y1' ∈ Ylift' Λ F F',
      ∀ y2'' ∈ Ylift' Λ F F'', y1 - y2 ∈ Xsp F → y2'' - β y1' ∈ Xsp F'' →
      ∀ al al' : E, SgRel F F' y1 y1' al al' →
        SgRel F F'' y2 y2'' (a * al + b * al') (c * al + d * al')) :
    ∀ p ∈ (Formalism.HermitianLatticeCounting.LocalIntegralStructure.ZZ g : Set (E × E)),
      (a * p.1 + b * p.2, c * p.1 + d * p.2) ∈ (Formalism.HermitianLatticeCounting.LocalIntegralStructure.ZZ g : Set (E × E)) := by
  rintro ⟨al, al'⟩ hZ
  have hgE : (g : E) ≠ 0 := Nat.cast_ne_zero.2 H'.g0
  obtain ⟨y, hy, y', hy', h⟩ := lemma_two_exists_lifts Λ H'.lat F F' H'.zt H'.zt' H'.G al al'
  have hc'' : IsCompl (UUE Λ F F'') (Hp Λ F F'') := by
    unfold Hp
    rw [show UUE Λ F F'' = U2 F F'' from H''.hU]
    exact double_span_is_compl_orth F F'' H''.G
  have hN := d_normals_gen hp hc'' hA3''
  have h'' := G1 y hy y (hN.1 y hy) y' hy' (β y') (hN.2 y' hy') (by simp) (by simp) al al' h
  have hloc : ∀ P : HeightOneSpectrum (𝓞 E), _ := fun P =>
    d_NN_int H''.zt H''.zt' (a_HInd F F'' H''.G) H''.hU H''.g0 H''.gen P
      (d_NN_transfer hp H'.hU hA3' P hy.2 hy'.2 (d_step1_NN H' P hZ hy hy' h))
      ((d_sg_comp H'').1 h'')
  simp only [add_zero, sub_zero] at hloc
  obtain ⟨c1, hc1⟩ := d_int_of_local _ (fun P => (hloc P).1)
  obtain ⟨c2, hc2⟩ := d_int_of_local _ (fun P => (hloc P).2.1)
  obtain ⟨c3, hc3⟩ := d_int_of_local _ (fun P => (hloc P).2.2)
  refine ⟨⟨c1, hc1⟩, ⟨c2, hc2⟩, c3, ?_⟩
  rw [hc3]
  field_simp
end Formalism.MainNotions.LatticeGluingRadicals
