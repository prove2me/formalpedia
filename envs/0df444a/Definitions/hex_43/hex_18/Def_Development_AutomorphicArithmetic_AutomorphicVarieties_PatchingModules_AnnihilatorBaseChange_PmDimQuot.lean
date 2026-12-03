-- Prove2me | Definitions.hex_43.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_PmDimQuot
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_PmDimQuot
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T03:48:44.032611+00:00
-- url     : https://prove2.me/theorems/4318bfd6-3d83-5c37-9688-6ad65c10cbc9
-- title:
--   Pm Dim Quot
-- statement:
--   Definitions and structural lemmas for Pm Dim Quot, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/AnnihilatorBaseChange/PmDimQuot.lean

import Definitions.hex_cc.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_SpecializationMapCompUniversalSection
import Definitions.hex_11.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_YPrime
import Definitions.hex_2c.hex_d3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCplLift
import Definitions.hex_db.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCplFlat
import Mathlib
import Definitions.hex_20.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCplModfree
import Definitions.hex_06.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCmPatch
import Definitions.hex_30.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCplMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa UpperTheory.V.Pa.Core
open scoped TensorProduct


