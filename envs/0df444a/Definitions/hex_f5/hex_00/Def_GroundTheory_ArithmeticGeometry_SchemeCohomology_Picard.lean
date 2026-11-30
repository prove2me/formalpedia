-- Prove2me | Definitions.hex_f5.hex_00.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_Picard
-- name    : GroundTheory_ArithmeticGeometry_SchemeCohomology_Picard
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:09:54.917377+00:00
-- url     : https://prove2.me/theorems/f5005032-8f0e-40a0-8d00-8f9ed1755eed
-- title:
--   Picard
-- statement:
--   Definitions and structural lemmas for Picard, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/Picard.lean

import Mathlib
import Definitions.hex_98.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_InvertibleDual
import Theorems.hex_c7.hex_15.Thm_GroundTheory_Arith_SchemeCoh_IsInvertibleSheaf_dual
import Theorems.hex_83.hex_c4.Thm_GroundTheory_Arith_SchemeCoh_IsInvertibleSheaf_tensor
import Theorems.hex_65.hex_d9.Thm_GroundTheory_Arith_SchemeCoh_isInvertibleSheaf_unit
import Theorems.hex_1c.hex_f6.Thm_GroundTheory_Arith_SchemeCoh_isIso_dualEval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry TopologicalSpace
universe u
namespace GroundTheory.Arith.SchemeCoh
section
variable {X : Scheme.{u}}
lemma toSkeleton_dualSheaf_mul {L : X.Modules} (hL : IsInvertibleSheaf L) :
    toSkeleton (dualSheaf L) * toSkeleton L = 1 := by
  rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
  have := isIso_dualEval hL
  exact congr_toSkeleton_of_iso (asIso (dualEval L))
noncomputable def unitOfInvertible {L : X.Modules} (hL : IsInvertibleSheaf L) :
    (Skeleton X.Modules)ˣ where
  val := toSkeleton L
  inv := toSkeleton (dualSheaf L)
  val_inv := by rw [mul_comm]; exact toSkeleton_dualSheaf_mul hL
  inv_val := toSkeleton_dualSheaf_mul hL
end
variable (X : Scheme.{u})
noncomputable def picardSubgroup : Subgroup (Skeleton X.Modules)ˣ where
  carrier := {v | ∃ L : X.Modules, IsInvertibleSheaf L ∧ toSkeleton L = (v : Skeleton X.Modules)}
  mul_mem' := by
    rintro v w ⟨L, hL, hv⟩ ⟨M, hM, hw⟩
    exact ⟨L ⊗ M, hL.tensor hM, by rw [Units.val_mul, Skeleton.toSkeleton_tensorObj, hv, hw]⟩
  one_mem' := ⟨𝟙_ X.Modules, isInvertibleSheaf_unit, rfl⟩
  inv_mem' := by
    rintro v ⟨L, hL, hv⟩
    refine ⟨dualSheaf L, hL.dual, ?_⟩
    change toSkeleton (dualSheaf L) = ((v⁻¹ : (Skeleton X.Modules)ˣ) : Skeleton X.Modules)
    apply Units.eq_inv_of_mul_eq_one_left
    rw [← hv, mul_comm]
    exact toSkeleton_dualSheaf_mul hL
abbrev Pic : Type (u + 1) := ↥(picardSubgroup X)
variable {X}
namespace Pic
noncomputable def mk (L : X.Modules) (hL : IsInvertibleSheaf L) : Pic X :=
  ⟨unitOfInvertible hL, L, hL, rfl⟩
def toClass (p : Pic X) : Skeleton X.Modules := ((p : ↥(picardSubgroup X)) : (Skeleton X.Modules)ˣ)
end Pic
end GroundTheory.Arith.SchemeCoh


