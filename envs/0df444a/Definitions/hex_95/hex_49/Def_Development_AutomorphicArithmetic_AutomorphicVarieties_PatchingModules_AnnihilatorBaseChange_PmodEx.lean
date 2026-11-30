-- Prove2me | Definitions.hex_95.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_PmodEx
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_PmodEx
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T12:04:50.512351+00:00
-- url     : https://prove2.me/theorems/9549866a-43a2-5f12-be04-5322f43af1fb
-- title:
--   Pmod Ex
-- statement:
--   Definitions and structural lemmas for Pmod Ex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/AnnihilatorBaseChange/PmodEx.lean

import Definitions.hex_cc.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_SpecializationMapCompUniversalSection
import Definitions.hex_18.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_QuotientRegularAtOfQuotientFreeOverPowerSeries
import Definitions.hex_59.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_ExistsUltraLimitPairOfEventualQuotientMaps
import Definitions.hex_63.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_ExistsPowMaximalIdealSmulFiniteEqZero
import Definitions.hex_67.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_YCplMemOf
import Definitions.hex_fa.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_FibEquiv
import Definitions.hex_fb.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_Patched
import Mathlib
import Definitions.hex_12.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_QRegScal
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


