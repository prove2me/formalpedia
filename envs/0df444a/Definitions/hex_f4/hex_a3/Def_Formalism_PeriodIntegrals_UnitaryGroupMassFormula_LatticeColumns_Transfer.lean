-- Prove2me | Definitions.hex_f4.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_Transfer
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_Transfer
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:22:56.855663+00:00
-- url     : https://prove2.me/theorems/f4a311ce-96c1-5657-a4c9-ba872479843e
-- title:
--   Transfer
-- statement:
--   Definitions and structural lemmas for Transfer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/Transfer.lean

import Definitions.hex_7d.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_ClassCount
import Definitions.hex_08.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Bridge
import Definitions.hex_e8.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxGroup
import Definitions.hex_a1.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictRing
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_68.hex_75.Thm_Formalism_L2_SG_Sub_mem_stabT
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_51.hex_74.Thm_PI_MassDataKppVolLemmas_Bridge_mat
import Theorems.hex_fe.hex_33.Thm_PI_MassDataKppVolLemmas_Bridge_tf_injective
import Theorems.hex_3c.hex_36.Thm_PI_MassDataKppVolLemmas_Bridge_tf_surjective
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
namespace PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.PoincareInHH PI.MassDataKppVolLemmas
open scoped TensorProduct
open Matrix
def tfE (I : Formalism.MainNotions.S.AutInst) (hb : AdBridgeIso I) : I.Gf ≃* HA (Af I.F) I.cm.sig I.J :=
  MulEquiv.ofBijective (tfHom I hb) ⟨Bridge_tf_injective I hb, Bridge_tf_surjective I hb⟩
theorem ratV_eq_swap (I : Formalism.MainNotions.S.AutInst) (w : Fin I.n → I.E) :
    ratV (F := I.F) (Af I.F) w = fun i => swapE I (Formalism.UG.inclE (F := I.F) (Af I.F) (w i)) := by
  funext i
  simp [ratV, swapE, Formalism.UG.inclE, inclR]
theorem lin_tf_fix_iff (I : Formalism.MainNotions.S.AutInst) (hb : AdBridgeIso I) (x : I.Gf) (w : Fin I.n → I.E) :
    lin (Af I.F) I.cm.sig I.J (tf I hb x) (ratV (F := I.F) (Af I.F) w) = ratV (F := I.F) (Af I.F) w ↔
      I.fmat x *ᵥ (fun i => Formalism.UG.inclE (F := I.F) (Af I.F) (w i)) =
        (fun i => Formalism.UG.inclE (F := I.F) (Af I.F) (w i)) := by
  have hm := Bridge_mat I hb x
  simp only [lin, Matrix.mulVecLin_apply]
  rw [hm, ratV_eq_swap]
  have key : ∀ v : Fin I.n → I.E ⊗[I.F] Af I.F,
      (I.fmat x).map (swapE I) *ᵥ (fun i => swapE I (v i)) = fun i => swapE I ((I.fmat x *ᵥ v) i) := by
    intro v
    funext i
    exact (RingHom.map_mulVec (swapE I : I.E ⊗[I.F] Af I.F →+* Af I.F ⊗[I.F] I.E) (I.fmat x) v i).symm
  rw [key]
  constructor
  · intro h
    funext i
    exact (swapE I).injective (congrFun h i)
  · intro h
    rw [h]
theorem mem_Hfin_iff {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (x : X.B.I.Gf) :
    x ∈ PoincareSetting.Hfin X u ↔ tf X.B.I hb x ∈ Hsub (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u) := by
  unfold Hsub
  rw [mem_stabT]
  simp only [lin_tf_fix_iff]
  show (∀ y ∈ PoincareSetting.fixSet X u, X.B.I.fmat x *ᵥ Formalism.L2.SG.HidaSetting.incl X.B.I y =
    Formalism.L2.SG.HidaSetting.incl X.B.I y) ↔ _
  constructor
  · intro h b
    refine Fin.addCases (fun i => ?_) (fun j => ?_) b
    · rw [tupH, Fin.append_left]
      refine Fin.lastCases ?_ (fun k => ?_) i
      · rw [F0, Fin.snoc_last]
        exact h _ (Or.inr rfl)
      · rw [F0, Fin.snoc_castSucc]
        exact h _ (Or.inl (Or.inl ⟨k, rfl⟩))
    · rw [tupH, Fin.append_right]
      exact h _ (Or.inl (Or.inr ⟨j, rfl⟩))
  · intro h y hy
    rcases hy with ((⟨a, rfl⟩ | ⟨a, rfl⟩) | hz)
    · have := h (Fin.castAdd D.R.rS (Fin.castSucc a))
      rw [tupH, Fin.append_left, F0, Fin.snoc_castSucc] at this
      exact this
    · have := h (Fin.natAdd (D.R.rS + 1) a)
      rw [tupH, Fin.append_right] at this
      exact this
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      have := h (Fin.castAdd D.R.rS (Fin.last D.R.rS))
      rw [tupH, Fin.append_left, F0, Fin.snoc_last] at this
      exact this
theorem map_Hfin {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) :
    (PoincareSetting.Hfin X u).map (tfE X.B.I hb).toMonoidHom =
      Hsub (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u) := by
  ext y
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_Hfin_iff X hb u x).1 hx
  · intro hy
    obtain ⟨x, rfl⟩ := Bridge_tf_surjective X.B.I hb y
    exact ⟨x, (mem_Hfin_iff X hb u x).2 hy, rfl⟩
def hE {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) :
    ↥(PoincareSetting.Hfin X u) ≃* ↥(Hsub (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u)) :=
  ((tfE X.B.I hb).subgroupMap (PoincareSetting.Hfin X u)).trans (MulEquiv.subgroupCongr (map_Hfin X hb u))
end PIW.MassDataColumns


