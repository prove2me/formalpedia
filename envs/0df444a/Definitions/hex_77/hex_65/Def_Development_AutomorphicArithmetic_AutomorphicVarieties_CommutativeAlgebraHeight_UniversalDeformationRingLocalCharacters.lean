-- Prove2me | Definitions.hex_77.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_UniversalDeformationRingLocalCharacters
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_UniversalDeformationRingLocalCharacters
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T13:09:30.352279+00:00
-- url     : https://prove2.me/theorems/7765145c-2fb1-5ebc-9bc7-e34644497f8b
-- title:
--   Universal Deformation Ring Local Characters
-- statement:
--   Definitions and structural lemmas for Universal Deformation Ring Local Characters, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/UniversalDeformationRingLocalCharacters.lean

import Definitions.hex_7e.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_FinDefs
import Definitions.hex_09.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_UniversalOrdinaryDeterminantRing
import Definitions.hex_99.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_UnivLift
import Definitions.hex_a6.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_UnivCond
import Definitions.hex_4f.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoRes
import Definitions.hex_52.hex_63.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocallyConstantOfKernel
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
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
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


set_option autoImplicit false
open TensorProduct IsLocalRing Polynomial UpperTheory.V.W UpperTheory.V.Alg UpperTheory.V.CA
def toMat {G R : Type} [Group G] [CommRing R] (ψ : G →* Rˣ) : G →* Matrix Unit Unit R where
  toFun g := Matrix.of fun _ _ => (ψ g : R)
  map_one' := by ext a b; simp
  map_mul' g h := by ext a b; simp [Matrix.mul_apply]
noncomputable def ofMat {G R : Type} [Group G] [CommRing R] (ρ : G →* Matrix Unit Unit R) : G →* Rˣ :=
  MonoidHom.toHomUnits
    { toFun := fun g => ρ g () ()
      map_one' := by simp
      map_mul' := fun g h => by simp [Matrix.mul_apply] }


