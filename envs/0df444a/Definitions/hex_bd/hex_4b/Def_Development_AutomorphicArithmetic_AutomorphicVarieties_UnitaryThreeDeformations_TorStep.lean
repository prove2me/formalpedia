-- Prove2me | Definitions.hex_bd.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TorStep
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TorStep
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T13:04:19.614426+00:00
-- url     : https://prove2.me/theorems/bd4bfe22-aed7-45d3-87c9-6e597946d97b
-- title:
--   Tor Step
-- statement:
--   Definitions and structural lemmas for Tor Step, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/TorStep.lean

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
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
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
namespace UpperTheory.V.UnitaryThreeInertia.TorStep
section
variable {R : Type} [CommRing R]
theorem commute_tor {z : GG 3 R} (hz : z.mat.IsDiag) (t : Rˣ) : Commute (GG.ofGL (tor R t)) z := by
  have h : sgnAct 3 R z.right (tor R t) = tor R t := by
    rcases Int.units_eq_one_or z.right with h | h
    · rw [h, sgnAct_one]
    · rw [h, sgnAct_neg_one, theta_tor]
  refine SemidirectProduct.ext ?_ (by simp)
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl, sgnAct_one, h]
  apply Units.ext
  have hz' : z.left.val = diagonal z.left.val.diag := (Matrix.IsDiag.diagonal_diag hz).symm
  rw [Units.val_mul, Units.val_mul, hz', tor_val, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _
variable {O : Type} [CommRing O] [Algebra O R] (𝒜 : ℤ → Submodule O R) [GradedAlgebra 𝒜]
end
abbrev chr {O D : Type} [CommRing O] [Group D] (Ψ : D →* Oˣ) (A : Type) [CommRing A] [Algebra O A] : D →* Aˣ :=
  (Units.map (algebraMap O A).toMonoidHom).comp Ψ
def twist {A D : Type} [CommRing A] [Group D] (χ : D →* Aˣ) (u : D →* GG 3 A) (hu : ∀ g, (u g).mat.IsDiag) :
    D →* GG 3 A where
  toFun g := GG.ofGL (tor A (χ g)) * u g
  map_one' := by simp
  map_mul' g h := by
    rw [map_mul, map_mul, map_mul, map_mul]
    exact (commute_tor (hu g) (χ h)).mul_mul_mul_comm _ _
end UpperTheory.V.UnitaryThreeInertia.TorStep


