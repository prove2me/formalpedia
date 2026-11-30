-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.Obs.red_of_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:57:14.39827+00:00
-- url     : https://prove2.me/submissions/b6644b50-ff76-41c4-b64d-0767518a4ec7

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_80.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_AdRepBaseLiftApply
import Definitions.hex_87.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TriangularConditionAtLOfFirstOrderDeformation
import Definitions.hex_ef.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LocAtDeformD
import Definitions.hex_05.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LocAtDeformU
import Definitions.hex_9f.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ExistsSetLift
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
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.Obs
variable {O R N : Type} [CommRing O] [CommRing R] [IsLocalRing R] [Algebra O R] [AddCommGroup N] [Module O N]
  {D : Type} [Group D]
variable {ε : N →ₗ[O] R}
variable {O R R' : Type} [CommRing O] [CommRing R] [IsLocalRing R] [Algebra O R] [CommRing R'] [IsLocalRing R']
  [Algebra O R']
namespace UpperTheory.V.UnitaryThreeInertia.Obs
theorem _root_.solution {D : Type} [Group D] (p : R →ₐ[O] R') (η : D →* ℤˣ) (Ψ : D →* Oˣ) (g : D) (x : GG 3 R)
    (hx : EntIn (maximalIdeal R') ((GG.map (p : R →+* R') x).mat - ((r0 η Ψ g).mat).map (algebraMap O R'))) :
    EntIn (maximalIdeal R) (x.mat - ((r0 η Ψ g).mat).map (algebraMap O R)) := by
  intro a b
  have h := hx a b
  rw [GG.map_mat] at h
  simp only [Matrix.sub_apply, Matrix.map_apply] at h ⊢
  by_contra hn
  have hu : IsUnit (x.mat a b - algebraMap O R ((r0 η Ψ g).mat a b)) :=
    (IsLocalRing.notMem_maximalIdeal).1 hn
  have hu' := hu.map (p : R →+* R')
  rw [map_sub, RingHom.coe_coe, AlgHom.commutes] at hu'
  exact (IsLocalRing.notMem_maximalIdeal).2 hu' h
end UpperTheory.V.UnitaryThreeInertia.Obs
