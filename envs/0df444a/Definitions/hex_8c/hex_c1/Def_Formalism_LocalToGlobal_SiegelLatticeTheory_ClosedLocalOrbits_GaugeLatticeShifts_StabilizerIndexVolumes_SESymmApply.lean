-- Prove2me | Definitions.hex_8c.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_SESymmApply
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_SESymmApply
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T04:19:22.051788+00:00
-- url     : https://prove2.me/theorems/8cc12728-cae9-5c89-950c-9173499bb1e8
-- title:
--   SESymm Apply
-- statement:
--   Definitions and structural lemmas for SESymm Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/SESymmApply.lean

import Mathlib
import Definitions.hex_91.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StClosed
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
open NumberField Matrix
namespace Formalism.L2.SG.Pf.StabilizerIndexVolumes
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E}
  {ι : Type} [Fintype ι] [DecidableEq ι]
def gramOf (g : ι → S.V) : Matrix ι ι E := fun k l => S.hT (g k) (g l)
def coordL (g : ι → S.V) (k : ι) : S.V →ₗ[E] E := ∑ l, ((gramOf g)⁻¹ k l) • S.hT (g l)
def cOf (g : ι → S.V) (v : S.V) : ι → E := fun k => coordL g k v
theorem cOf_eq (g : ι → S.V) (v : S.V) : cOf g v = (gramOf g)⁻¹ *ᵥ (fun l => S.hT (g l) v) := by
  ext k
  simp [cOf, coordL, Matrix.mulVec, dotProduct, LinearMap.sum_apply]
theorem cOf_add (g : ι → S.V) (v w : S.V) : cOf g (v + w) = cOf g v + cOf g w := by
  ext k; simp [cOf]
theorem cOf_g (g : ι → S.V) (hG : IsUnit (gramOf g).det) (m : ι) : cOf g (g m) = Pi.single m 1 := by
  rw [cOf_eq]
  have : (fun l => S.hT (g l) (g m)) = (gramOf g) *ᵥ (Pi.single m 1) := by
    ext l; simp [gramOf, Matrix.mulVec_single]
  rw [this, Matrix.mulVec_mulVec, nonsing_inv_mul _ hG, Matrix.one_mulVec]
theorem cOf_comb (g : ι → S.V) (hG : IsUnit (gramOf g).det) (v : S.V) (y : ι → E) :
    cOf g (v + ∑ m, y m • g m) = cOf g v + y := by
  rw [cOf_add]
  congr 1
  have : cOf g (∑ m, y m • g m) = ∑ m, y m • cOf g (g m) := by
    ext k; simp [cOf, map_sum]
  rw [this]
  simp only [cOf_g g hG]
  ext k; simp [Pi.single_apply]
def sL (g : ι → S.V) (X : Matrix ι ι E) : S.V →ₗ[E] S.V :=
  LinearMap.id + ∑ m, ∑ k, ((X - 1) m k) • (coordL g k).smulRight (g m)
theorem sL_apply (g : ι → S.V) (X : Matrix ι ι E) (v : S.V) :
    sL g X v = v + ∑ m, ((X - 1) *ᵥ cOf g v) m • g m := by
  simp only [sL, LinearMap.add_apply, LinearMap.id_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, smul_smul, cOf]
theorem cOf_sL (g : ι → S.V) (hG : IsUnit (gramOf g).det) (X : Matrix ι ι E) (v : S.V) :
    cOf g (sL g X v) = X *ᵥ cOf g v := by
  rw [sL_apply, cOf_comb g hG, Matrix.sub_mulVec, Matrix.one_mulVec]; abel
theorem sL_comp (g : ι → S.V) (hG : IsUnit (gramOf g).det) (X Y : Matrix ι ι E) (v : S.V) :
    sL g X (sL g Y v) = sL g (X * Y) v := by
  rw [sL_apply g X, cOf_sL g hG, sL_apply g Y, sL_apply g (X * Y), add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← add_smul]
  congr 1
  simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, Pi.sub_apply]
  ring
theorem sL_one (g : ι → S.V) (v : S.V) : sL g 1 v = v := by
  rw [sL_apply]; simp
def sE (g : ι → S.V) (hG : IsUnit (gramOf g).det) (X Y : Matrix ι ι E) (hXY : X * Y = 1) (hYX : Y * X = 1) :
    S.V ≃ₗ[E] S.V :=
  LinearEquiv.ofLinearMap (sL g X) (sL g Y)
    (by ext v; simp only [LinearMap.comp_apply, LinearMap.id_apply]; rw [sL_comp g hG, hXY, sL_one])
    (by ext v; simp only [LinearMap.comp_apply, LinearMap.id_apply]; rw [sL_comp g hG, hYX, sL_one])
end Formalism.L2.SG.Pf.StabilizerIndexVolumes


