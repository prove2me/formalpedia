-- Prove2me | solution 1 for UpperTheory.PicD.Data.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:37:27.121923+00:00
-- url     : https://prove2.me/submissions/e7f9a23d-c485-48d7-a0af-2be9a765c501

import Definitions.hex_ce.hex_71.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TorsorRelSelfIffExistsCoboundary
import Definitions.hex_c3.hex_49.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsInvertibleModuleOfLocallyTrivialCocycle
import Definitions.hex_fd.hex_99.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_InvertibleModuleEquivOfSameCocycle
import Definitions.hex_c4.hex_8e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RelAddTensorProductOfRel
import Definitions.hex_96.hex_f9.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_PicMain
import Theorems.hex_f3.hex_84.Thm_UpperTheory_PicD_Data_Rel_congr
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_56.hex_15.Thm_GlobalTheory_SymAlg_baseChangeEquiv_tmul
import Theorems.hex_26.hex_13.Thm_UpperTheory_PicD_theta_apply
import Theorems.hex_e9.hex_4d.Thm_UpperTheory_exists_invertibleModule_of_locallyTrivial_cocycle
import Theorems.hex_b2.hex_e8.Thm_UpperTheory_invertibleModule_equiv_of_same_cocycle
import Theorems.hex_d9.hex_d3.Thm_UpperTheory_rel_add_tensorProduct_of_rel
import Theorems.hex_12.hex_d3.Thm_UpperTheory_torsorRel_self_iff_exists_coboundary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.SymAlg.baseChangeEquiv_tmul
attribute [local simp] UpperTheory.PicD.theta_apply



set_option autoImplicit false
open CategoryTheory TensorProduct
open UpperTheory UpperTheory.PicD UpperTheory.PicD.Data
variable (P : Data)
namespace UpperTheory.PicD.Data
theorem _root_.solution (A : Type) [CommRing A] (Z : AddSubgroup (P.S1.obj (CommRingCat.of A))) (hZ : ∀ z ∈ Z, P.LocEx z) :
    ∃ φ : Z →+ Additive (CommRing.Pic A), ∀ z : Z, φ z = 0 ↔ ∃ y, P.dd A y = z.1 := by
  classical
  have hex : ∀ z : Z, ∃ N : CommRing.Pic A, P.Rel z.1 N := by
    intro z
    obtain ⟨M, i1, i2, hinv, hrel⟩ := UpperTheory.exists_invertibleModule_of_locallyTrivial_cocycle P A z.1 (hZ z.1 z.2)
    exact ⟨CommRing.Pic.mk A M, Rel.congr P hrel (CommRing.Pic.mk.linearEquiv A M).symm⟩
  choose f hf using hex
  have hone : ∀ z : Z, f z = 1 ↔ P.Rel z.1 A := by
    intro z
    rw [← CommRing.Pic.mk_eq_self (M := f z), CommRing.Pic.mk_eq_one_iff]
    constructor
    · rintro ⟨e⟩
      exact Rel.congr P (hf z) e
    · intro hA
      exact UpperTheory.invertibleModule_equiv_of_same_cocycle P A z.1 _ _ (hf z) hA
  have hmul : ∀ x y : Z, f (x + y) = f x * f y := by
    intro x y
    rw [CommRing.Pic.mul_eq_tensor]
    exact ((CommRing.Pic.mk_eq_iff).mpr
      (UpperTheory.invertibleModule_equiv_of_same_cocycle P A (x + y).1 _ _ (UpperTheory.rel_add_tensorProduct_of_rel P A x.1 y.1 _ _ (hf x) (hf y)) (hf (x + y)))).symm
  refine ⟨{ toFun := fun z => Additive.ofMul (f z), map_zero' := ?_, map_add' := ?_ }, ?_⟩
  · show Additive.ofMul (f 0) = Additive.ofMul 1
    congr 1
    exact (hone 0).mpr ((UpperTheory.torsorRel_self_iff_exists_coboundary P A _).mpr ⟨0, by simp⟩)
  · intro x y
    show Additive.ofMul (f (x + y)) = Additive.ofMul (f x * f y)
    rw [hmul]
  · intro z
    show Additive.ofMul (f z) = 0 ↔ _
    rw [ofMul_eq_zero, hone, UpperTheory.torsorRel_self_iff_exists_coboundary]
end UpperTheory.PicD.Data
