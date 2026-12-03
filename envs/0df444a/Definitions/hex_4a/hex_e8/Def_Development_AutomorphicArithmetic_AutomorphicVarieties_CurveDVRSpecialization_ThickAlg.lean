-- Prove2me | Definitions.hex_4a.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ThickAlg
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ThickAlg
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T21:01:01.938574+00:00
-- url     : https://prove2.me/theorems/4ae89348-7797-5162-b2b0-53ddb237ddda
-- title:
--   Thick Alg
-- statement:
--   Definitions and structural lemmas for Thick Alg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/ThickAlg.lean

import Definitions.hex_09.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_UniversalOrdinaryDeterminantRing
import Definitions.hex_c5.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmap
import Definitions.hex_8f.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_UnipTorsion
import Definitions.hex_8d.hex_8e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IrreducibleSpans_Burnside
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix Polynomial UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.W UpperTheory.V.CA
namespace UpperTheory.V.Pr.Thick
section Th
variable {n : ℕ} {A Q G : Type} [CommRing A] [CommRing Q] [Group G]
def th (f : A →+* Q) (σ : G →* Matrix (Fin n) (Fin n) Q) : MonoidAlgebra A G →+* Matrix (Fin n) (Fin n) Q :=
  (GDet.repAlg σ Q).toRingHom.comp (MonoidAlgebra.mapRingHom G f)
theorem th_apply (f : A →+* Q) (σ : G →* Matrix (Fin n) (Fin n) Q) (y : MonoidAlgebra A G) :
    th f σ y = GDet.repAlg σ Q (MonoidAlgebra.mapRingHom G f y) := rfl
@[simp] theorem th_single (f : A →+* Q) (σ : G →* Matrix (Fin n) (Fin n) Q) (g : G) (a : A) :
    th f σ (MonoidAlgebra.single g a) = f a • σ g := by
  simp [th_apply, GDet.repAlg, MonoidAlgebra.lift_single]
end Th
section Field
variable {κ K G : Type} [Field κ] [Field K] [Group G]
def mid {E R : Type} [Ring E] [CommRing R] (τ : E →+* Matrix (Fin 3) (Fin 3) R)
    (h : ∀ y, τ y 1 0 = 0 ∧ τ y 1 2 = 0) : E →+* R where
  toFun y := τ y 1 1
  map_one' := by simp
  map_mul' a b := by simp [Matrix.mul_apply, Fin.sum_univ_three, h a]
  map_zero' := by simp
  map_add' a b := by simp
end Field
section Unip
variable {l : ℕ} [Fact l.Prime] {G : GFrame l} {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O] {n : ℕ}
  {r : Resid G O n} (B : UniversalOrdinaryDeterminantRing r) {Q : Type} [CommRing Q] [IsLocalRing Q]
end Unip
end UpperTheory.V.Pr.Thick
end


