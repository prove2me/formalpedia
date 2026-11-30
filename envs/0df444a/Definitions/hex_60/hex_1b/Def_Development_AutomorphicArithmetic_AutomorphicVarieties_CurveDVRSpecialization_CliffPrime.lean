-- Prove2me | Definitions.hex_60.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_CliffPrime
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_CliffPrime
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T13:01:11.109291+00:00
-- url     : https://prove2.me/theorems/601b542d-0d76-58a7-8e7c-0bbf441138d7
-- title:
--   Cliff Prime
-- statement:
--   Definitions and structural lemmas for Cliff Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/CliffPrime.lean

import Definitions.hex_6e.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_IsUnitOrIsUnitOfAddOne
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
open Matrix UpperTheory.V.U3 Module
section
variable {G κ V : Type} [Group G] [Field κ] [AddCommGroup V] [Module κ V]
def eig (σ : G →* Module.End κ V) {U : Subgroup G} (μ : U →* κˣ) : Submodule κ V where
  carrier := {v | ∀ u : U, σ u v = (μ u : κ) • v}
  add_mem' ha hb u := by rw [map_add, ha u, hb u, smul_add]
  zero_mem' u := by simp
  smul_mem' c a ha u := by rw [map_smul, ha u, smul_comm]
@[reducible] def conjAct (U : Subgroup G) [U.Normal] : MulAction G (U →* κˣ) where
  smul g μ := μ.comp (MulAut.conjNormal g⁻¹).toMonoidHom
  one_smul μ := by
    change μ.comp _ = μ
    ext u; simp
  mul_smul a b μ := by
    change μ.comp _ = (μ.comp _).comp _
    ext u; simp
attribute [local instance] conjAct
end


