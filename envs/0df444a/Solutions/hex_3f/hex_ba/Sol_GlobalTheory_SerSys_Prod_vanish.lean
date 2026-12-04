-- Prove2me | solution 1 for GlobalTheory.SerSys.Prod.vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:38:23.980477+00:00
-- url     : https://prove2.me/submissions/b485fecb-c44e-4a9f-9809-75cca38ca9c2

import Mathlib
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemChainVecsDet
import Definitions.hex_5d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LabelEqOfSuppAdds
import Definitions.hex_04.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesIdempotentMulOfMapsToParabolicInduction
import Theorems.hex_e7.hex_1b.Thm_GlobalTheory_SerSys_Prod_blk_eq_par
import Theorems.hex_9d.hex_60.Thm_GlobalTheory_SerSys_Prod_exists_eq_par
import Theorems.hex_45.hex_2b.Thm_GlobalTheory_SerSys_Prod_single_mul_eN
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_26.hex_69.Thm_GlobalTheory_GLp_ParInd_InQ_mul
import Theorems.hex_00.hex_76.Thm_GlobalTheory_GLp_Supp_alg_apply
import Theorems.hex_b8.hex_31.Thm_GlobalTheory_GLq_Opp_commute_AB
import Theorems.hex_90.hex_30.Thm_GlobalTheory_GLq_Opp_commute_map
import Theorems.hex_ec.hex_5b.Thm_GlobalTheory_GLq_Opp_comp_alg
import Theorems.hex_03.hex_06.Thm_GlobalTheory_GLq_Opp_eN_comm
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_53.hex_2b.Thm_PI_CharIdemW_central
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
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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


section
noncomputable section
namespace GlobalTheory.SerSys.Prod
open Polynomial GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.GLp.Supp GlobalTheory.SerSys Formalism.MainNotions.ArithmeticCylinders TensorProduct GlobalTheory.GLq.Opp MonoidAlgebra
open scoped Classical
variable {g : ℕ} [Fact g.Prime] {a b : ℕ}
private theorem asAlgebraHom_mapDomain_apply_eq_sum {G H U : Type} [Group G] [Fintype G] [Group H] [AddCommGroup U] [Module ℂ U]
    (ρ : Representation ℂ H U) (i : G →* H) (c : MonoidAlgebra ℂ G) (w : U) :
    ρ.asAlgebraHom (mapDomainAlgHom ℂ ℂ i c) w = ∑ x, c.coeff x • ρ (i x) w := by
  rw [← comp_alg, GlobalTheory.GLp.Supp.alg_apply]
  rfl
variable {V W W' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup W'] [Module ℂ W']
end GlobalTheory.SerSys.Prod
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SerSys GlobalTheory.SerSys.Prod
open Polynomial GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.GLp.Supp GlobalTheory.SerSys Formalism.MainNotions.ArithmeticCylinders TensorProduct GlobalTheory.GLq.Opp MonoidAlgebra
open scoped Classical
variable {g : ℕ} [Fact g.Prime] {a b : ℕ}
namespace GlobalTheory.SerSys.Prod
theorem _root_.solution (S : Sys g) {U : Type} [AddCommGroup U] [Module ℂ U] (ρ : Representation ℂ (Gn g (a + b)) U)
    (F f₁ f₂ : (ZMod g)[X]) (hF : F ≠ f₁ * f₂) (u : U) :
    ρ.asAlgebraHom (eN g finSumFinEquiv * mapDomainAlgHom ℂ ℂ (inA finSumFinEquiv) (S.e a f₁) *
      mapDomainAlgHom ℂ ℂ (inB finSumFinEquiv) (S.e b f₂) * S.e (a + b) F) u = 0 := by
  have hNA0 : Commute (eN g finSumFinEquiv)
      (mapDomainAlgHom ℂ ℂ (inA (g := g) (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b))) (S.e a f₁)) :=
    commute_map (inA finSumFinEquiv) (eN g finSumFinEquiv)
      (fun (x : Gn g a) (c : ℂ) => eN_comm finSumFinEquiv x (1 : Gn g b) c) (S.e a f₁)
  have hNB0 : Commute (eN g finSumFinEquiv)
      (mapDomainAlgHom ℂ ℂ (inB (g := g) (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b))) (S.e b f₂)) :=
    commute_map (inB finSumFinEquiv) (eN g finSumFinEquiv)
      (fun (y : Gn g b) (c : ℂ) => eN_comm finSumFinEquiv (1 : Gn g a) y c) (S.e b f₂)
  have hAB0 := commute_AB (g := g) (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b)) (S.e a f₁) (S.e b f₂)
  set N : MonoidAlgebra ℂ (Gn g (a + b)) := eN g finSumFinEquiv with hN
  set A := mapDomainAlgHom ℂ ℂ (inA (g := g) (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b))) (S.e a f₁) with hA
  set B := mapDomainAlgHom ℂ ℂ (inB (g := g) (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b))) (S.e b f₂) with hB
  have hNA : Commute N A := hNA0
  have hNB : Commute N B := hNB0
  have hAB : Commute A B := hAB0
  have hAA : A * A = A := by rw [hA, ← map_mul, S.idem]
  have hBB : B * B = B := by rw [hB, ← map_mul, S.idem]
  set v := ρ.asAlgebraHom (N * A * B * S.e (a + b) F) u with hv
  have eA : A * (N * A * B * S.e (a + b) F) = N * A * B * S.e (a + b) F := by
    calc A * (N * A * B * S.e (a + b) F) = (A * N) * A * B * S.e (a + b) F := by simp only [mul_assoc]
      _ = N * (A * A) * B * S.e (a + b) F := by rw [← hNA.eq]; simp only [mul_assoc]
      _ = N * A * B * S.e (a + b) F := by rw [hAA]
  have hvA : ρ.asAlgebraHom A v = v := by
    rw [hv, ← Module.End.mul_apply, ← map_mul, eA]
  have eB : B * (N * A * B * S.e (a + b) F) = N * A * B * S.e (a + b) F := by
    calc B * (N * A * B * S.e (a + b) F) = (B * N) * A * B * S.e (a + b) F := by simp only [mul_assoc]
      _ = N * (B * A) * B * S.e (a + b) F := by rw [← hNB.eq]; simp only [mul_assoc]
      _ = N * A * (B * B) * S.e (a + b) F := by rw [← hAB.eq]; simp only [mul_assoc]
      _ = N * A * B * S.e (a + b) F := by rw [hBB]
  have hvB : ρ.asAlgebraHom B v = v := by
    rw [hv, ← Module.End.mul_apply, ← map_mul, eB]
  have hrad : ∀ w : Gn g (a + b), InPar a (w : Mt g (a + b)) → tl a (w : Mt g (a + b)) = 1 →
      br a b (w : Mt g (a + b)) = 1 → ρ w v = v := by
    intro w h0 h1 h2
    obtain ⟨C, rfl⟩ := exists_eq_par w h0 h1 h2
    have e1 : ρ (par finSumFinEquiv 1 C 1) v =
        ρ.asAlgebraHom (single (par finSumFinEquiv 1 C 1) (1 : ℂ)) v := by
      rw [Representation.asAlgebraHom_single, one_smul]
    have eC : single (par finSumFinEquiv 1 C 1) (1 : ℂ) * (N * A * B * S.e (a + b) F) =
        N * A * B * S.e (a + b) F := by
      calc single (par finSumFinEquiv 1 C 1) (1 : ℂ) * (N * A * B * S.e (a + b) F)
        = (single (par finSumFinEquiv 1 C 1) (1 : ℂ) * eN g finSumFinEquiv) * A * B * S.e (a + b) F := by
            rw [hN]; simp only [mul_assoc]
        _ = N * A * B * S.e (a + b) F := by rw [single_mul_eN, hN]
    rw [e1, hv, ← Module.End.mul_apply, ← map_mul, eC]
  have hsumA : ∑ x : Gn g a, (S.e a f₁).coeff x • ρ (blk a b (a + b) x 1) v = v := by
    simp only [blk_eq_par]
    conv_rhs => rw [← hvA]
    rw [hA, asAlgebraHom_mapDomain_apply_eq_sum]
    rfl
  have hsumB : ∑ y : Gn g b, (S.e b f₂).coeff y • ρ (blk a b (a + b) 1 y) v = v := by
    simp only [blk_eq_par]
    conv_rhs => rw [← hvB]
    rw [hB, asAlgebraHom_mapDomain_apply_eq_sum]
    rfl
  have hm := S.mul a b (a + b) rfl f₁ f₂ U ρ v hrad hsumA hsumB
  have h0 : ρ.asAlgebraHom (S.e (a + b) (f₁ * f₂)) v = 0 := by
    rw [hv, ← Module.End.mul_apply, ← map_mul, ← S.central (a + b) F (N * A * B), ← mul_assoc,
      S.orth _ _ _ (Ne.symm hF), zero_mul, map_zero, LinearMap.zero_apply]
  rw [← hm]
  exact h0
end GlobalTheory.SerSys.Prod
