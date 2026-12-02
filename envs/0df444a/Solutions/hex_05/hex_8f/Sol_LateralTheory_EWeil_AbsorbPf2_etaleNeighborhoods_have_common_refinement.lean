-- Prove2me | solution 1 for LateralTheory.EWeil.AbsorbPf2.etaleNeighborhoods_have_common_refinement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T16:47:58.394678+00:00
-- url     : https://prove2.me/submissions/915fb869-b26a-496f-8efe-095dec4eb289

import Definitions.hex_41.hex_f3.Def_Development_EtaleCohomology_WeilConjectures_AbsorbPf
import Definitions.hex_99.hex_14.Def_Development_EtaleCohomology_WeilConjectures_EtaleNeighborhoodsHaveCommonRefinement
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_8d.hex_42.Thm_LateralTheory_EWeil_AbsorbPf_comp_val
import Theorems.hex_b9.hex_6f.Thm_LateralTheory_EWeil_AbsorbPf_id_val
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
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.AbsorbPf2
namespace LateralTheory.EWeil.AbsorbPf2
theorem _root_.solution : LateralTheory.EWeil.AbsorbPf.Pair := by
  intro A B C Ω _ ι gB gC hB hC φB φC hφB hφC
  letI := gB.hom.toAlgebra
  letI := gC.hom.toAlgebra
  letI := ι.toAlgebra
  haveI : Algebra.Etale A B := (RingHom.etale_algebraMap (R := A) (S := B)).mp hB
  haveI : Algebra.Etale A C := (RingHom.etale_algebraMap (R := A) (S := C)).mp hC
  let φB' : B →ₐ[A] Ω := { φB with commutes' := fun a => RingHom.congr_fun hφB a }
  let φC' : C →ₐ[A] Ω := { φC with commutes' := fun a => RingHom.congr_fun hφC a }
  let L := Algebra.TensorProduct.lift φB' φC' (fun _ _ => Commute.all _ _)
  refine ⟨CommRingCat.of (B ⊗[A] C), CommRingCat.ofHom (algebraMap A (B ⊗[A] C)), L.toRingHom,
    CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom,
    CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := A) (A := B) (B := C)).toRingHom,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · haveI : Algebra.Etale B (B ⊗[A] C) := inferInstance
    haveI : Algebra.Etale A (B ⊗[A] C) := Algebra.Etale.comp A B (B ⊗[A] C)
    exact (RingHom.etale_algebraMap (R := A) (S := B ⊗[A] C)).mpr inferInstance
  · ext a; exact L.commutes a
  · ext a
    show (gB.hom a) ⊗ₜ[A] (1 : C) = algebraMap A (B ⊗[A] C) a
    rw [Algebra.TensorProduct.algebraMap_apply]; rfl
  · ext a
    show (1 : B) ⊗ₜ[A] (gC.hom a) = algebraMap A (B ⊗[A] C) a
    rw [Algebra.TensorProduct.algebraMap_apply]
    exact (Algebra.TensorProduct.tmul_one_eq_one_tmul (R := A) (A := B) (B := C) a).symm
  · ext b
    show L (b ⊗ₜ 1) = φB b
    simp [L, φB']
  · ext c
    show L (1 ⊗ₜ c) = φC c
    simp [L, φC']
end LateralTheory.EWeil.AbsorbPf2
