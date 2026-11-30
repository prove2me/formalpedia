-- Prove2me | Definitions.hex_2a.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocVolKap
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocVolKap
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T08:20:45.992052+00:00
-- url     : https://prove2.me/theorems/2ab15e71-b9cd-46de-9255-cf660b573ab7
-- title:
--   Loc Vol Kap
-- statement:
--   Definitions and structural lemmas for Loc Vol Kap, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocVolKap.lean

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4c.hex_e6.Thm_Formalism_UG_P_bc_mem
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
namespace Formalism.L2.SG.LocVolKap
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.HidaSetting
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
section Sc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
end Sc
section Comp
variable (I : Formalism.MainNotions.S.AutInst) (v : HeightOneSpectrum (𝓞 I.F))
def rhoE : I.E ⊗[I.F] Af I.F →+* Fv I.F v ⊗[I.F] I.E :=
  ((Algebra.TensorProduct.map (evalV I.F v) (AlgHom.id I.F I.E)).comp
    (Algebra.TensorProduct.comm I.F I.E (Af I.F)).toAlgHom).toRingHom
theorem rhoE_tmul (x : I.E) (a : Af I.F) : rhoE I v (x ⊗ₜ[I.F] a) = evalV I.F v a ⊗ₜ[I.F] x := by
  simp [rhoE]
theorem rhoE_inclE (x : I.E) : rhoE I v (Formalism.UG.inclE (F := I.F) (Af I.F) x) = inclR (Fv I.F v) x := by
  show rhoE I v (x ⊗ₜ[I.F] (1 : Af I.F)) = (1 : Fv I.F v) ⊗ₜ[I.F] x
  rw [rhoE_tmul, map_one]
theorem rhoE_sig : (rhoE I v).comp (Formalism.UG.sigR I.cm.sig (Af I.F)) =
    (sigR (Fv I.F v) I.cm.sig).comp (rhoE I v) := by
  apply RingHom.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [RingHom.comp_apply]
    rw [show Formalism.UG.sigR I.cm.sig (Af I.F) (a ⊗ₜ[I.F] b) = I.cm.sig a ⊗ₜ[I.F] b by
      simp [Formalism.UG.sigR], rhoE_tmul, rhoE_tmul]
    simp [sigR]
  | add x y hx hy =>
    simp only [RingHom.comp_apply, map_add] at *
    rw [hx, hy]
theorem bc_rhoE_mem (x : I.Gf) :
    Formalism.UG.bc (rhoE I v) (x : GL (Fin I.n) (I.E ⊗[I.F] Af I.F)) ∈ HR (Fv I.F v) I.cm.sig I.J := by
  have h := Formalism.UG.P.bc_mem (Formalism.UG.sigR I.cm.sig (Af I.F)) (sigR (Fv I.F v) I.cm.sig) (rhoE I v)
    (rhoE_sig I v) (I.J.map (Formalism.UG.inclE (F := I.F) (Af I.F))) x (by exact x.2)
  have hJ : (I.J.map (Formalism.UG.inclE (F := I.F) (Af I.F))).map (rhoE I v) = JR (Fv I.F v) I.J := by
    ext i j
    simp [JR, rhoE_inclE]
  rw [hJ] at h
  exact h
def kap (x : I.Gf) : HA (Fv I.F v) I.cm.sig I.J :=
  (⟨Formalism.UG.bc (rhoE I v) (x : GL (Fin I.n) (I.E ⊗[I.F] Af I.F)), bc_rhoE_mem I v x⟩ :
    HR (Fv I.F v) I.cm.sig I.J)
def rhoV (w : Fin I.n → I.E ⊗[I.F] Af I.F) : Fin I.n → Fv I.F v ⊗[I.F] I.E := fun i => rhoE I v (w i)
end Comp
section Lat
variable (I : Formalism.MainNotions.S.AutInst) (v : HeightOneSpectrum (𝓞 I.F))
end Lat
section Lat2
variable (I : Formalism.MainNotions.S.AutInst) (v : HeightOneSpectrum (𝓞 I.F))
end Lat2
section Main
open Formalism.BasicNotions
variable {D : D7} (X : HidaSetting D)
end Main
end Formalism.L2.SG.LocVolKap


