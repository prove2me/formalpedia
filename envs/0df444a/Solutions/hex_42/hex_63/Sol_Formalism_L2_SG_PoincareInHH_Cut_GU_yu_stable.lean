-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.GU.yu_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:24:36.642155+00:00
-- url     : https://prove2.me/submissions/113cc351-cc58-43fa-8d1b-c64d89b130d1

import Mathlib
import Definitions.hex_d6.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuDefs
import Definitions.hex_60.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHLatOfLattice
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_69.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuGlob
import Theorems.hex_5a.hex_b1.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_xu_inv_fix
import Theorems.hex_25.hex_2a.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_conj_fix
import Theorems.hex_72.hex_2e.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_xu_e
import Theorems.hex_68.hex_79.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_xu_f
import Theorems.hex_17.hex_69.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_transport_fixes_z
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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


section
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.Pf
open Matrix NumberField
open scoped TensorProduct
namespace Formalism.L2.SG.PoincareInHH.Cut.GU
open Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
private theorem hA_eq_dotProduct_sigR (x y : VA X.B.I) :
    hA X.B.I x y = (fun i => Formalism.UG.sigR X.B.I.cm.sig (Af X.B.I.F) (x i)) ⬝ᵥ ((X.B.I.J.map ⇑(Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F))) *ᵥ y) := by
  simp only [hA, Formalism.UG.hform, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
private theorem dotProduct_mulVec_eq_transpose (A : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F)) (a b : VA X.B.I) :
    (A *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (Aᵀ *ᵥ b) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
private theorem hA_fmat_mulVec (κ : X.B.I.Gf) (x y : VA X.B.I) :
    hA X.B.I (X.B.I.fmat κ *ᵥ x) (X.B.I.fmat κ *ᵥ y) = hA X.B.I x y := by
  have hκ : Formalism.UG.cT (Formalism.UG.sigR X.B.I.cm.sig (Af X.B.I.F)) (X.B.I.fmat κ) * (X.B.I.J.map ⇑(Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F))) * X.B.I.fmat κ = X.B.I.J.map ⇑(Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F)) := κ.2
  rw [hA_eq_dotProduct_sigR, hA_eq_dotProduct_sigR]
  have e1 : (fun i => Formalism.UG.sigR X.B.I.cm.sig (Af X.B.I.F) ((X.B.I.fmat κ *ᵥ x) i)) =
      ((X.B.I.fmat κ).map (Formalism.UG.sigR X.B.I.cm.sig (Af X.B.I.F))) *ᵥ (fun i => Formalism.UG.sigR X.B.I.cm.sig (Af X.B.I.F) (x i)) := by
    funext i
    exact RingHom.map_mulVec _ _ _ i
  have e2 : ((X.B.I.fmat κ).map (Formalism.UG.sigR X.B.I.cm.sig (Af X.B.I.F)))ᵀ = Formalism.UG.cT (Formalism.UG.sigR X.B.I.cm.sig (Af X.B.I.F)) (X.B.I.fmat κ) := rfl
  rw [e1, dotProduct_mulVec_eq_transpose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, e2, hκ]
section QuotGen
variable {E V : Type} [Field E] [NumberField E] [StarRing E] [AddCommGroup V] [Module E V]
  [FiniteDimensional E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
end QuotGen
end Formalism.L2.SG.PoincareInHH.Cut.GU
end
end

set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.Pf
open Matrix NumberField
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.PoincareInHH.Cut.GU
open Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.PoincareInHH.Cut.GU
theorem _root_.solution (η : X.B.I.Gf) (hη : η ∈ Hfin X u) (hK : (X.xu u)⁻¹ * η * X.xu u ∈ X.B.I.Kset)
    (v : VA X.B.I) (hv : v ∈ Yu X u) : X.B.I.fmat ((X.xu u)⁻¹ * η * X.xu u) *ᵥ v ∈ Yu X u := by
  set κ := (X.xu u)⁻¹ * η * X.xu u with hκdef
  have hv' : YP X u v := hv
  show YP X u _
  unfold YP at hv' ⊢
  obtain ⟨hv1, hv2, hv3, hv4⟩ := hv'
  have hKs : ∀ x : VA X.B.I, x ∈ X.B.I.Lf ↔ X.B.I.fmat κ *ᵥ x ∈ X.B.I.Lf := hK
  have hηi : η⁻¹ ∈ Hfin X u := inv_mem hη
  have hinv : ∀ w ∈ fixSet X u, ∀ p : VA X.B.I, X.B.I.fmat (X.xu u) *ᵥ p = incl X.B.I w →
      X.B.I.fmat κ⁻¹ *ᵥ p = X.B.I.fmat (X.xu u)⁻¹ *ᵥ incl X.B.I w := by
    intro w hw p hp
    have e : κ⁻¹ = (X.xu u)⁻¹ * η⁻¹ * X.xu u := by rw [hκdef]; group
    rw [e]
    exact conj_fix X u η⁻¹ hηi p w hw hp
  have hmove : ∀ a : VA X.B.I,
      hA X.B.I a (X.B.I.fmat κ *ᵥ v) = hA X.B.I (X.B.I.fmat κ⁻¹ *ᵥ a) v := by
    intro a
    have e : a = X.B.I.fmat κ *ᵥ (X.B.I.fmat κ⁻¹ *ᵥ a) := by
      rw [Matrix.mulVec_mulVec]
      simp only [Formalism.MainNotions.S.AutInst.fmat, Subgroup.coe_inv, Units.mul_inv, Matrix.one_mulVec]
    conv_lhs => rw [e]
    exact hA_fmat_mulVec X κ _ _
  refine ⟨(hKs v).1 hv1, fun a => ?_, fun a => ?_, ?_⟩
  · rw [hmove]
    have hw : X.eR a ∈ fixSet X u := by
      unfold fixSet
      exact Or.inl (Or.inl (Set.mem_range_self a))
    rw [hinv _ hw _ (xu_e X u a), xu_inv_fix X u (xu_e X u a)]
    exact hv2 a
  · rw [hmove]
    have hw : X.fR a ∈ fixSet X u := by
      unfold fixSet
      exact Or.inl (Or.inr (Set.mem_range_self a))
    rw [hinv _ hw _ (xu_f X u a), xu_inv_fix X u (xu_f X u a)]
    exact hv3 a
  · rw [hmove]
    have hw : X.zR u ∈ fixSet X u := by
      unfold fixSet
      exact Or.inr (Set.mem_singleton _)
    rw [hinv _ hw _ (transport_fixes_z X u)]
    exact hv4
end Formalism.L2.SG.PoincareInHH.Cut.GU
