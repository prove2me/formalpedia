-- Prove2me | Definitions.hex_d0.hex_b2.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_DistinctCharacterUnits
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_DistinctCharacterUnits
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T10:12:04.568939+00:00
-- url     : https://prove2.me/theorems/d0b250fb-31ef-535e-8a5c-52ee48fa7def
-- title:
--   Distinct Character Units
-- statement:
--   Definitions and structural lemmas for Distinct Character Units, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/DistinctCharacterUnits.lean

import Definitions.hex_45.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_FiniteDimensionalTranslationCoordinates
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands UpperTheory.TNZ
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.NonzeroTypeTheory
namespace DistinctCharacterUnits
end DistinctCharacterUnits
end UpperTheory.NonzeroTypeTheory


