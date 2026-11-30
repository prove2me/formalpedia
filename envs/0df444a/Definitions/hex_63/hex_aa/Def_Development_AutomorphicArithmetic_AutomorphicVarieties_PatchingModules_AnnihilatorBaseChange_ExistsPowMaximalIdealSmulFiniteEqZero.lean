-- Prove2me | Definitions.hex_63.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_ExistsPowMaximalIdealSmulFiniteEqZero
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_ExistsPowMaximalIdealSmulFiniteEqZero
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:36:15.464989+00:00
-- url     : https://prove2.me/theorems/63aa9f50-9636-4e73-b83d-be7d83a02ecc
-- title:
--   Exists Pow Maximal Ideal Smul Finite Eq Zero
-- statement:
--   Definitions and structural lemmas for Exists Pow Maximal Ideal Smul Finite Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/AnnihilatorBaseChange/ExistsPowMaximalIdealSmulFiniteEqZero.lean

import Definitions.hex_cc.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_SpecializationMapCompUniversalSection
import Definitions.hex_50.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_KjMap
import Definitions.hex_e5.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_SmulPowLeOfStep
import Definitions.hex_ca.hex_8c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FiniteModuleMaximalIdealAnnihilation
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


