-- Prove2me | solution 1 for LateralTheory.EWeil.AbsorbPf4.etaleNeighborhoods_equalize_parallel_maps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T16:49:06.507189+00:00
-- url     : https://prove2.me/submissions/3f400ac7-fc2e-4611-a2e2-745f0344d21b

import Definitions.hex_41.hex_f3.Def_Development_EtaleCohomology_WeilConjectures_AbsorbPf
import Definitions.hex_14.hex_e1.Def_Development_EtaleCohomology_WeilConjectures_EtaleNeighborhoodsEqualizeParallelMaps
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_8d.hex_42.Thm_LateralTheory_EWeil_AbsorbPf_comp_val
import Theorems.hex_5d.hex_4c.Thm_LateralTheory_EWeil_AbsorbPf_et_comp
import Theorems.hex_b9.hex_6f.Thm_LateralTheory_EWeil_AbsorbPf_id_val
import Theorems.hex_45.hex_8d.Thm_LateralTheory_E_ColimPf_et_comp
import Theorems.hex_26.hex_33.Thm_LateralTheory_E_t_E3Cut_RE_comp
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] LateralTheory.EWeil.AbsorbPf.comp_val
attribute [local simp] LateralTheory.EWeil.AbsorbPf.id_val
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory LateralTheory.E.t_E3Cut TensorProduct
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.AbsorbPf4
namespace LateralTheory.EWeil.AbsorbPf4
theorem _root_.solution : LateralTheory.EWeil.AbsorbPf.Coeq := by
  intro A B C Ω _ ι gB gC hB hC φB φC hφB hφC u v hu hv hφu hφv
  letI := gB.hom.toAlgebra
  letI := gC.hom.toAlgebra
  letI := ι.toAlgebra
  haveI : Algebra.Etale A B := (RingHom.etale_algebraMap (R := A) (S := B)).mp hB
  let uA : B →ₐ[A] C := { u.hom with commutes' := fun a => RingHom.congr_fun (congrArg CommRingCat.Hom.hom hu) a }
  let vA : B →ₐ[A] C := { v.hom with commutes' := fun a => RingHom.congr_fun (congrArg CommRingCat.Hom.hom hv) a }
  let φB' : B →ₐ[A] Ω := { φB with commutes' := fun a => RingHom.congr_fun hφB a }
  let φC' : C →ₐ[A] Ω := { φC with commutes' := fun a => RingHom.congr_fun hφC a }
  let P : B ⊗[A] B →ₐ[A] C := Algebra.TensorProduct.lift uA vA (fun _ _ => Commute.all _ _)
  let t := Algebra.FormallyUnramified.elem A B
  let ε : C := P t
  have key : ∀ b : B, u.hom b * ε = v.hom b * ε := by
    intro b
    have h1 := congrArg P (Algebra.FormallyUnramified.one_tmul_mul_elem (R := A) (S := B) b)
    simp only [map_mul, P, Algebra.TensorProduct.lift_tmul, map_one, one_mul, mul_one] at h1
    exact h1.symm
  have hPφ : φC'.comp P = φB'.comp (Algebra.TensorProduct.lmul' A) := by
    apply Algebra.TensorProduct.ext'
    intro x y
    simp only [AlgHom.comp_apply, P, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lmul'_apply_tmul, map_mul]
    show φC (u.hom x) * φC (v.hom y) = φB x * φB y
    rw [← RingHom.comp_apply, hφu, ← RingHom.comp_apply, hφv]
  have hε : φC ε = 1 := by
    have := congrArg (fun F : B ⊗[A] B →ₐ[A] Ω => F t) hPφ
    simp only [AlgHom.comp_apply] at this
    change φC ε = _
    rw [show φC ε = φC' (P t) from rfl, this, Algebra.FormallyUnramified.lmul_elem, map_one]
  have hεu : IsUnit (φC ε) := by rw [hε]; exact isUnit_one
  let w : C ⟶ CommRingCat.of (Localization.Away ε) := CommRingCat.ofHom (algebraMap C (Localization.Away ε))
  have hw : Et w := by
    change (algebraMap C (Localization.Away ε)).Etale
    rw [RingHom.etale_algebraMap]
    infer_instance
  refine ⟨CommRingCat.of (Localization.Away ε), gC ≫ w, IsLocalization.Away.lift ε hεu, w,
    LateralTheory.EWeil.AbsorbPf.et_comp hC hw, ?_, rfl, IsLocalization.Away.lift_comp ε hεu, ?_⟩
  · rw [CommRingCat.hom_comp, ← RingHom.comp_assoc]
    have e1 : (IsLocalization.Away.lift ε hεu).comp w.hom = φC := IsLocalization.Away.lift_comp ε hεu
    rw [e1, hφC]
  · ext b
    change algebraMap C (Localization.Away ε) (u.hom b) = algebraMap C (Localization.Away ε) (v.hom b)
    have hU := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away ε) ε
    have := congrArg (algebraMap C (Localization.Away ε)) (key b)
    rw [map_mul, map_mul] at this
    exact (hU.mul_left_inj).mp this
end LateralTheory.EWeil.AbsorbPf4
