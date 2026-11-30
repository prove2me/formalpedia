-- Prove2me | solution 1 for Formalism.L2.G.Model.lo_isEdge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T09:43:35.594055+00:00
-- url     : https://prove2.me/submissions/bf625143-dd47-4c1c-ac9c-3f77ecba2418

import Definitions.hex_e5.hex_11.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_MkP
import Definitions.hex_6d.hex_39.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_LoBlockActComp
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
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
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems MvPolynomial Formalism.G0
variable {p : ℕ}
namespace Formalism.L2.G.Model
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV) (A : GL (Fin (G.P.m + 1)) (G.P.Qq v))
    (e : Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1)) (he : IsEdge p (G.P.n' v) G.P.r e) :
    IsEdge p (G.P.n' v) G.P.r (lo_edge G v A e) := by
  have hid1 : (nt_phi (G.P.W v) A).comp (nt_phi (G.P.W v) A⁻¹) = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, nt_phi, LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, LinearMap.id_apply]
    rw [Units.mul_inv, Matrix.one_mulVec]
  have hid2 : (nt_phi (G.P.W v) A⁻¹).comp (nt_phi (G.P.W v) A) = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, nt_phi, LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, LinearMap.id_apply]
    rw [Units.inv_mul, Matrix.one_mulVec]
  have hmm : ∀ S : Submodule (G.P.W v) (Fin (G.P.m + 1) → G.P.Qq v), (S.map (nt_phi (G.P.W v) A)).map (nt_phi (G.P.W v) A⁻¹) = S := by
    intro S; rw [← Submodule.map_comp, hid2, Submodule.map_id]
  obtain ⟨hs, ht, hle, hpp, hcard⟩ := he
  have hlat : ∀ S : Submodule (G.P.W v) (Fin (G.P.m + 1) → G.P.Qq v), IsLattice (G.P.W v) S → IsLattice (G.P.W v) (S.map (nt_phi (G.P.W v) A)) := by
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨(A : Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) (G.P.Qq v)) * g, ?_, ?_⟩
    · rw [Matrix.det_mul]; exact (Matrix.isUnits_det_units A).mul hg
    · unfold colSpan
      rw [Submodule.map_span, ← Set.range_comp]
      congr 2
  let φe : (Fin (G.P.m + 1) → G.P.Qq v) ≃ₗ[(G.P.W v)] (Fin (G.P.m + 1) → G.P.Qq v) := LinearEquiv.ofLinear (nt_phi (G.P.W v) A) (nt_phi (G.P.W v) A⁻¹) hid1 hid2
  refine ⟨hlat _ hs, hlat _ ht, Submodule.map_mono hle, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(p : (G.P.W v)) • x, hpp x hx, map_smul _ _ _⟩
  · rw [← hcard]
    show Nat.card (↥(e.tgt.map (φe : (Fin (G.P.m + 1) → G.P.Qq v) →ₗ[(G.P.W v)] (Fin (G.P.m + 1) → G.P.Qq v))) ⧸ _) = _
    have hPQ : (Submodule.comap e.tgt.subtype e.src).map (φe.submoduleMap e.tgt : ↥e.tgt →ₗ[(G.P.W v)] _) =
        Submodule.comap (e.tgt.map (φe : (Fin (G.P.m + 1) → G.P.Qq v) →ₗ[(G.P.W v)] (Fin (G.P.m + 1) → G.P.Qq v))).subtype
          (e.src.map (φe : (Fin (G.P.m + 1) → G.P.Qq v) →ₗ[(G.P.W v)] (Fin (G.P.m + 1) → G.P.Qq v))) := by
      ext y
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, by simp⟩
      · rintro ⟨z, hz, hzy⟩
        obtain ⟨x, hx, hxy⟩ := y.2
        refine ⟨⟨x, hx⟩, ?_, Subtype.ext (by simpa using hxy)⟩
        have hzx : z = x := φe.injective (hzy.trans hxy.symm)
        have hxs : x ∈ e.src := hzx ▸ hz
        exact hxs
    exact (Nat.card_congr (Submodule.Quotient.equiv _ _ (φe.submoduleMap e.tgt) hPQ).toEquiv).symm
end Formalism.L2.G.Model
