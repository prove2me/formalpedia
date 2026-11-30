-- Prove2me | Definitions.hex_9f.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ExistsSetLift
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ExistsSetLift
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T13:19:30.62958+00:00
-- url     : https://prove2.me/theorems/9fc75118-fd77-5918-8547-b49c9f6a5f1c
-- title:
--   Exists Set Lift
-- statement:
--   Definitions and structural lemmas for Exists Set Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/ExistsSetLift.lean

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_80.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_AdRepBaseLiftApply
import Definitions.hex_87.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TriangularConditionAtLOfFirstOrderDeformation
import Definitions.hex_ef.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LocAtDeformD
import Definitions.hex_05.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LocAtDeformU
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
namespace UpperTheory.V.UnitaryThreeInertia.Obs
variable {O R N : Type} [CommRing O] [CommRing R] [IsLocalRing R] [Algebra O R] [AddCommGroup N] [Module O N]
  {D : Type} [Group D]
structure Sm (ε : N →ₗ[O] R) : Prop where
  mem : ∀ y, ε y ∈ maximalIdeal R
  kill : ∀ x ∈ maximalIdeal R, ∀ y, x * ε y = 0
def act (η : D →* ℤˣ) (Ψ : D →* Oˣ) (g : D) (Y : Matrix (Fin 3) (Fin 3) N) : Matrix (Fin 3) (Fin 3) N :=
  fun a b => ((Ψ g ^ wt a b : Oˣ) : O) • (if η g = 1 then Y a b else -Y b.rev a.rev)
variable {ε : N →ₗ[O] R}
theorem Sm.sq (h : Sm ε) (X Y : Matrix (Fin 3) (Fin 3) N) : X.map ε * Y.map ε = 0 := by
  ext a b
  simp [Matrix.mul_apply, h.kill _ (h.mem _)]
def Sm.exGL (h : Sm ε) (Y : Matrix (Fin 3) (Fin 3) N) : GL (Fin 3) R where
  val := 1 + Y.map ε
  inv := 1 - Y.map ε
  val_inv := by simp [Matrix.add_mul, Matrix.mul_sub, h.sq]
  inv_val := by simp [Matrix.mul_add, Matrix.sub_mul, h.sq]
def Sm.ex (h : Sm ε) (Y : Matrix (Fin 3) (Fin 3) N) : GG 3 R := GG.ofGL (h.exGL Y)
section Coc
variable (h : Sm ε) (η : D →* ℤˣ) (Ψ : D →* Oˣ)
end Coc
section Lift
variable {O R R' : Type} [CommRing O] [CommRing R] [IsLocalRing R] [Algebra O R] [CommRing R'] [IsLocalRing R']
  [Algebra O R']
abbrev incl (O : Type) [CommRing O] [Algebra O R] (I : Ideal R) : I →ₗ[O] R := I.subtype.restrictScalars O
end Lift
end UpperTheory.V.UnitaryThreeInertia.Obs


