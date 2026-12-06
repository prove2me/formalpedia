-- Prove2me | Definitions.hex_d5.hex_2d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_SiegelLeviBlockAevalStable
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_SiegelLeviBlockAevalStable
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T21:13:52.746091+00:00
-- url     : https://prove2.me/theorems/d52dd4dc-2426-52a9-ac9c-301828cdcb54
-- title:
--   Siegel Levi Block Aeval Stable
-- statement:
--   Definitions and structural lemmas for Siegel Levi Block Aeval Stable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/SiegelLeviBlockAevalStable.lean

import Definitions.hex_ba.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_6d.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsRestrictionBlockEmbeddingIntertwinesLie
import Definitions.hex_ab.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AlgModOfInjectiveIntertwining
import Definitions.hex_9f.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_CenterUActionMemAdjoinCapOp
import Definitions.hex_fb.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_QdetGeneratesUniversalEnvelopingCentre
import Definitions.hex_67.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AlgModBotOfMemAdjoinCommuting
import Definitions.hex_0a.hex_38.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AevalInter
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


