-- Prove2me | Definitions.hex_13.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AlgModQuantumDetLeviBlocksOfParabolic
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AlgModQuantumDetLeviBlocksOfParabolic
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T06:28:42.876143+00:00
-- url     : https://prove2.me/theorems/13f9bcbc-d880-51ee-9404-79e501f0d021
-- title:
--   Alg Mod Quantum Det Levi Blocks Of Parabolic
-- statement:
--   Definitions and structural lemmas for Alg Mod Quantum Det Levi Blocks Of Parabolic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/AlgModQuantumDetLeviBlocksOfParabolic.lean

import Definitions.hex_ba.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_ed.hex_fe.Def_Development_AutomorphicArithmetic_DivisorFrames_AlgebraicModSubmoduleQdetBlockOfGlRel
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding Matrix MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm UpperTheory.V.Af.Fin
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
namespace UpperTheory.V.QuantumDetLeviBlocks
def pw (ι V : Type) [AddCommGroup V] [Module ℂ V] :
    Module.End ℂ V →ₐ[ℂ] Module.End ℂ (ι → V) where
  toFun f := LinearMap.compLeft f ι
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
end UpperTheory.V.QuantumDetLeviBlocks


