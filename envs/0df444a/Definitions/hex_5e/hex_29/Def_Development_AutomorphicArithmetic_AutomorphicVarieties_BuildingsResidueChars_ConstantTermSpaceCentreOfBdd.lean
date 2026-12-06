-- Prove2me | Definitions.hex_5e.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ConstantTermSpaceCentreOfBdd
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ConstantTermSpaceCentreOfBdd
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T06:34:04.680466+00:00
-- url     : https://prove2.me/theorems/5e29986d-f26c-5804-b36e-759eceaeb55e
-- title:
--   Constant Term Space Centre Of Bdd
-- statement:
--   Definitions and structural lemmas for Constant Term Space Centre Of Bdd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ConstantTermSpaceCentreOfBdd.lean

import Definitions.hex_ba.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_1c.hex_52.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsAutomorphicFormOfBddSubmodule
import Definitions.hex_ce.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsConstantTermLinearMapEquivariantUniversalE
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


