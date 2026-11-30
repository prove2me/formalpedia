-- Prove2me | Definitions.hex_d8.hex_bb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorPicard
-- name    : GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorPicard
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T20:01:11.628984+00:00
-- url     : https://prove2.me/theorems/d8bb2176-323e-53a4-9696-2fb97fad2ce6
-- title:
--   Weil Divisor Picard
-- statement:
--   Definitions and structural lemmas for Weil Divisor Picard, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorPicard.lean

import Mathlib
import Definitions.hex_05.hex_82.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorInvertible
import Definitions.hex_f5.hex_00.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_Picard
import Theorems.hex_34.hex_37.Thm_GroundTheory_Arith_SchemeCoh_Pic_exists_mk
import Theorems.hex_2c.hex_b9.Thm_GroundTheory_Arith_SchemeCoh_Pic_mk_eq_mk_iff
import Theorems.hex_24.hex_e0.Thm_GroundTheory_Arith_SchemeCoh_Pic_mk_eq_one_iff
import Theorems.hex_26.hex_76.Thm_GroundTheory_Arith_SchemeCoh_Pic_mk_tensor
import Theorems.hex_0e.hex_17.Thm_GroundTheory_Arith_SchemeCoh_Pic_mk_unit
import Theorems.hex_ec.hex_a7.Thm_GroundTheory_Arith_SchemeCoh_exists_iso_divisorSheaf
import Theorems.hex_55.hex_4b.Thm_GroundTheory_Arith_SchemeCoh_isInvertibleSheaf_divisorSheaf
import Theorems.hex_f9.hex_a7.Thm_GroundTheory_Arith_SchemeCoh_nonempty_divisorSheaf_iso_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Arith.SchemeCoh
open CategoryTheory AlgebraicGeometry MonoidalCategory
universe u
variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsLocallyFactorial X]
noncomputable def weilDivisorToPic : WeilDivisor X →+ Additive (Pic X) where
  toFun D := Additive.ofMul (Pic.mk (divisorSheaf D) (isInvertibleSheaf_divisorSheaf D))
  map_zero' := by
    rw [ofMul_eq_zero, ← Pic.mk_unit, Pic.mk_eq_mk_iff]
    exact ⟨divisorSheafZeroIso.symm⟩
  map_add' D E := by
    rw [← ofMul_mul, ← Pic.mk_tensor]
    congr 1
    exact (Pic.mk_eq_mk_iff _ _).mpr ⟨(divisorTensorIso D E).symm⟩
lemma weilDivisorToPic_apply (D : WeilDivisor X) :
    weilDivisorToPic D =
      Additive.ofMul (Pic.mk (divisorSheaf D) (isInvertibleSheaf_divisorSheaf D)) := rfl
theorem ker_weilDivisorToPic : (weilDivisorToPic (X := X)).ker = principalDivisors X := by
  ext D
  rw [AddMonoidHom.mem_ker, weilDivisorToPic_apply, ofMul_eq_zero, Pic.mk_eq_one_iff,
    ← sub_zero D, ← nonempty_divisorSheaf_iso_iff, sub_zero]
  constructor
  · rintro ⟨e⟩
    exact ⟨e ≪≫ divisorSheafZeroIso⟩
  · rintro ⟨e⟩
    exact ⟨e ≪≫ divisorSheafZeroIso.symm⟩
theorem weilDivisorToPic_surjective : Function.Surjective (weilDivisorToPic (X := X)) := by
  intro p
  obtain ⟨L, hL, hp⟩ := Pic.exists_mk (Additive.toMul p)
  obtain ⟨D, ⟨e⟩⟩ := exists_iso_divisorSheaf hL
  refine ⟨D, ?_⟩
  rw [weilDivisorToPic_apply, ← ofMul_toMul p, ← hp]
  congr 1
  exact (Pic.mk_eq_mk_iff _ hL).mpr ⟨e.symm⟩
noncomputable def classGroupEquivPic : ClassGroup X ≃+ Additive (Pic X) :=
  (QuotientAddGroup.quotientAddEquivOfEq ker_weilDivisorToPic.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ weilDivisorToPic_surjective)
end GroundTheory.Arith.SchemeCoh


