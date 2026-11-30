-- Prove2me | Definitions.hex_18.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_QuotientRegularAtOfQuotientFreeOverPowerSeries
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_QuotientRegularAtOfQuotientFreeOverPowerSeries
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:35:12.371985+00:00
-- url     : https://prove2.me/theorems/18c943c2-fa4f-51a1-8bfd-7e80aab2b30e
-- title:
--   Quotient Regular At Of Quotient Free Over Power Series
-- statement:
--   Definitions and structural lemmas for Quotient Regular At Of Quotient Free Over Power Series, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/AnnihilatorBaseChange/QuotientRegularAtOfQuotientFreeOverPowerSeries.lean

import Definitions.hex_cc.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_SpecializationMapCompUniversalSection
import Definitions.hex_50.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_KjMap
import Definitions.hex_ec.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_QRegPS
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


