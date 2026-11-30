-- Prove2me | Definitions.hex_f2.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsAutomorphicFormWithPrescribedIwahoriValues
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsAutomorphicFormWithPrescribedIwahoriValues
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T12:20:43.687083+00:00
-- url     : https://prove2.me/theorems/f253eb00-0c4f-47f9-b442-6e9af9a2839f
-- title:
--   Exists Automorphic Form With Prescribed Iwahori Values
-- statement:
--   Definitions and structural lemmas for Exists Automorphic Form With Prescribed Iwahori Values, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsAutomorphicFormWithPrescribedIwahoriValues.lean

import Definitions.hex_41.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_CtrlDefs
import Definitions.hex_05.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsIwahoriCharacterExtendingTorusCharacter
import Definitions.hex_76.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsAutomorphicFunctionWithValuesOnCosetReps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Hi
noncomputable def rhoT {A B Ω m n : Type} [Group A] [Group B] [Field Ω] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (σ : A →* GL m Ω) (ξ : B →* GL n Ω) (ψ : B →* Ωˣ) :
    Representation Ω (A × B) (Matrix m n Ω) where
  toFun k :=
    { toFun := fun v => (ψ k.2 : Ω) • ((σ k.1 : Matrix m m Ω) * v * (ξ k.2 : Matrix n n Ω)ᵀ)
      map_add' := fun v w => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c v => by simp [smul_comm c] }
  map_one' := by
    refine LinearMap.ext fun v => ?_
    simp
  map_mul' k k' := by
    refine LinearMap.ext fun v => ?_
    simp [Matrix.mul_assoc, smul_smul, mul_comm]


