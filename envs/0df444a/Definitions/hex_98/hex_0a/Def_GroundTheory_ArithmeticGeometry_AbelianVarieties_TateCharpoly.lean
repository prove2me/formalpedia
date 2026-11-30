-- Prove2me | Definitions.hex_98.hex_0a.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_TateCharpoly
-- name    : GroundTheory_ArithmeticGeometry_AbelianVarieties_TateCharpoly
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T12:57:45.883618+00:00
-- url     : https://prove2.me/theorems/980a9e2b-1aab-4242-af9d-0c61a1da545d
-- title:
--   Tate Charpoly
-- statement:
--   Definitions and structural lemmas for Tate Charpoly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/TateCharpoly.lean

import Mathlib
import Definitions.hex_83.hex_96.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualQuadratic
import Definitions.hex_a6.hex_7b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairingTate
import Theorems.hex_06.hex_ce.Thm_GroundTheory_Arith_Abelian_Isogeny_homComp_toHom
import Theorems.hex_eb.hex_3d.Thm_GroundTheory_Arith_Abelian_Isogeny_pointMap_comp
import Theorems.hex_49.hex_99.Thm_GroundTheory_Arith_Abelian_Isogeny_pointMap_mulIsogeny
import Theorems.hex_c6.hex_d4.Thm_GroundTheory_Arith_Abelian_TateModule_map_apply
import Theorems.hex_de.hex_1b.Thm_GroundTheory_Arith_Abelian_TateModule_zero_apply
import Theorems.hex_23.hex_52.Thm_GroundTheory_Arith_Abelian_tateModule_basis
import Theorems.hex_9e.hex_b6.Thm_GroundTheory_Arith_Abelian_tateModule_free

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve PadicInt
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F]
namespace TateCharpoly
variable {E E' E'' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic] [E''.IsElliptic]
theorem homPt_homComp (R : isogHom E' E'') (Q : isogHom E E') :
    homPt (homComp R Q) = (homPt R).comp (homPt Q) := by
  by_cases hQ : Q = 0
  · subst hQ
    rw [homComp_zero_right, homPt_zero, homPt_zero, AddMonoidHom.comp_zero]
  by_cases hR : R = 0
  · subst hR
    rw [homComp_zero_left, homPt_zero, homPt_zero, AddMonoidHom.zero_comp]
  obtain ⟨φ, rfl⟩ : ∃ φ : Isogeny E E', φ.toHom = Q := ⟨isogOfHom Q hQ, rfl⟩
  obtain ⟨ψ, rfl⟩ : ∃ ψ : Isogeny E' E'', ψ.toHom = R := ⟨isogOfHom R hR, rfl⟩
  rw [Isogeny.homComp_toHom, homPt_toHom, homPt_toHom, homPt_toHom]
  ext P
  rw [AddMonoidHom.comp_apply, Isogeny.pointHom_apply, Isogeny.pointHom_apply,
    Isogeny.pointHom_apply, Isogeny.pointMap_comp]
theorem homId_eq_mulIsogeny : (homId : isogEnd E) = (mulIsogeny E 1 one_ne_zero).toHom := by
  rw [mulIsogeny_toHom, one_smul]
theorem homPt_homId : homPt (homId : isogEnd E) = AddMonoidHom.id _ := by
  rw [homId_eq_mulIsogeny, homPt_toHom]
  ext P
  rw [Isogeny.pointHom_apply, Isogeny.pointMap_mulIsogeny, one_smul, AddMonoidHom.id_apply]
end TateCharpoly
open TateCharpoly
variable {E : WeierstrassCurve F} [E.IsElliptic] (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
noncomputable def endTate : isogEnd E →+* Module.End ℤ_[ℓ] (TateModule ℓ E.toAffine.Point) where
  toFun a := TateModule.map (homPt a)
  map_one' := LinearMap.ext fun t => Subtype.ext <| funext fun k => by
    rw [TateModule.map_apply]
    show homPt (homId : isogEnd E) _ = _
    rw [homPt_homId]
    rfl
  map_mul' a b := LinearMap.ext fun t => Subtype.ext <| funext fun k => by
    rw [Module.End.mul_apply, TateModule.map_apply, TateModule.map_apply, TateModule.map_apply,
      isogEnd_mul_def, homPt_homComp, AddMonoidHom.comp_apply]
  map_zero' := LinearMap.ext fun t => Subtype.ext <| funext fun k => by
    rw [TateModule.map_apply, homPt_zero, AddMonoidHom.zero_apply]
    rfl
  map_add' a b := LinearMap.ext fun t => Subtype.ext <| funext fun k => by
    rw [LinearMap.add_apply, TateModule.map_apply, AddSubgroup.coe_add, Pi.add_apply,
      TateModule.map_apply, TateModule.map_apply, homPt_add, AddMonoidHom.add_apply]
variable {ℓ}
namespace TateCharpoly
end TateCharpoly
instance TateCharpoly.instFreeTateModule [hℓF : Fact ((ℓ : F) ≠ 0)] :
    Module.Free ℤ_[ℓ] (TateModule ℓ E.toAffine.Point) :=
  tateModule_free E ℓ hℓF.out
instance TateCharpoly.instFiniteTateModule [hℓF : Fact ((ℓ : F) ≠ 0)] :
    Module.Finite ℤ_[ℓ] (TateModule ℓ E.toAffine.Point) :=
  Module.Finite.of_basis (tateModule_basis E ℓ hℓF.out).some
end GroundTheory.Arith.Abelian


