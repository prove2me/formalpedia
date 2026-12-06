-- Prove2me | Definitions.hex_1e.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AlgebraicModuleOfVanishingBlock
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AlgebraicModuleOfVanishingBlock
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T06:31:09.020481+00:00
-- url     : https://prove2.me/theorems/1e6fce3d-2bae-57ad-a412-a7850f07a528
-- title:
--   Algebraic Module Of Vanishing Block
-- statement:
--   Definitions and structural lemmas for Algebraic Module Of Vanishing Block, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/AlgebraicModuleOfVanishingBlock.lean

import Definitions.hex_ba.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_13.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AlgModQuantumDetLeviBlocksOfParabolic
import Definitions.hex_67.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AlgModBotOfMemAdjoinCommuting
import Definitions.hex_fb.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_QdetGeneratesUniversalEnvelopingCentre
import Definitions.hex_9e.hex_5d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_GenGlRelationsAndCommuteOfIsLie
import Definitions.hex_29.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_UActionMemUnipotentInvariant
import Definitions.hex_c4.hex_d5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ArchExpSingleUnipotentEmbedding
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
def carry {M : Type} [AddCommGroup M] [Module ℂ M] (W Z : Submodule ℂ M) : Submodule ℂ (Module.End ℂ M) where
  carrier := {T | ∀ x ∈ W, T x ∈ Z}
  add_mem' h1 h2 x hx := Z.add_mem (h1 x hx) (h2 x hx)
  zero_mem' _ _ := Z.zero_mem
  smul_mem' c _ h x hx := Z.smul_mem c (h x hx)


