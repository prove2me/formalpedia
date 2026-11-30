-- Prove2me | Definitions.hex_9c.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Endomorphisms
-- name    : GroundTheory_ArithmeticGeometry_AbelianVarieties_Endomorphisms
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T12:53:05.322138+00:00
-- url     : https://prove2.me/theorems/9c98c326-ed26-5b89-bab7-b1014caf2894
-- title:
--   Endomorphisms
-- statement:
--   Definitions and structural lemmas for Endomorphisms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/Endomorphisms.lean

import Mathlib
import Definitions.hex_83.hex_96.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualQuadratic
import Theorems.hex_06.hex_ce.Thm_GroundTheory_Arith_Abelian_Isogeny_homComp_toHom
import Theorems.hex_eb.hex_3d.Thm_GroundTheory_Arith_Abelian_Isogeny_pointMap_comp
import Theorems.hex_49.hex_99.Thm_GroundTheory_Arith_Abelian_Isogeny_pointMap_mulIsogeny
import Theorems.hex_06.hex_04.Thm_GroundTheory_Arith_Abelian_isogOfHom_toHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] {E : WeierstrassCurve F}
  [E.IsElliptic]
noncomputable def endDual : isogEnd E →+ isogEnd E := homDual
noncomputable def endDeg (a : isogEnd E) : ℤ := homDeg a
noncomputable def endTrace (a : isogEnd E) : ℤ := degBilin a 1
theorem zsmul_homId_eq_intCast (n : ℤ) : n • (homId : isogEnd E) = (n : isogEnd E) :=
  zsmul_one n
theorem intCast_isogEnd_eq_zero {n : ℤ} (h : (n : isogEnd E) = 0) : n = 0 :=
  eq_zero_of_zsmul_homId (E := E) (by rw [zsmul_homId_eq_intCast, h])
theorem intCast_isogEnd_injective : Function.Injective (Int.cast : ℤ → isogEnd E) := by
  intro m n h
  have : ((m - n : ℤ) : isogEnd E) = 0 := by rw [Int.cast_sub, h, sub_self]
  exact sub_eq_zero.mp (intCast_isogEnd_eq_zero this)
instance : CharZero (isogEnd E) where
  cast_injective m n h := by
    have : ((m : ℤ) : isogEnd E) = ((n : ℤ) : isogEnd E) := by
      rw [Int.cast_natCast, Int.cast_natCast]; exact h
    exact_mod_cast intCast_isogEnd_injective this
theorem isogEnd_one_eq_mulIsogeny :
    (1 : isogEnd E) = (mulIsogeny E 1 one_ne_zero).toHom := by
  rw [mulIsogeny_toHom, one_smul]; rfl
theorem homPt_one : homPt (1 : isogEnd E) = AddMonoidHom.id E.toAffine.Point := by
  rw [isogEnd_one_eq_mulIsogeny, homPt_toHom]
  ext R
  rw [Isogeny.pointHom_apply, Isogeny.pointMap_mulIsogeny, one_smul]
  rfl
theorem homPt_mul (a b : isogEnd E) : homPt (a * b) = (homPt a).comp (homPt b) := by
  by_cases ha : a = 0
  · rw [ha, zero_mul, homPt_zero, AddMonoidHom.zero_comp]
  by_cases hb : b = 0
  · rw [hb, mul_zero, homPt_zero, AddMonoidHom.comp_zero]
  rw [← isogOfHom_toHom a ha, ← isogOfHom_toHom b hb, isogEnd_mul_def, Isogeny.homComp_toHom,
    homPt_toHom, homPt_toHom, homPt_toHom]
  ext R
  exact Isogeny.pointMap_comp _ _ R
noncomputable def endPointRingHom : isogEnd E →+* AddMonoid.End E.toAffine.Point where
  toFun := homPt
  map_one' := homPt_one
  map_mul' := homPt_mul
  map_zero' := homPt_zero
  map_add' := homPt_add
end GroundTheory.Arith.Abelian


