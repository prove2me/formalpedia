-- Prove2me | Definitions.hex_b1.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalStableOrbitalIntegralsWellDefinedStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalStableOrbitalIntegralsWellDefinedStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T00:51:28.087488+00:00
-- url     : https://prove2.me/theorems/b1a9e7f9-cda7-5b8c-bda9-73d5a6ac5910
-- title:
--   Local Stable Orbital Integrals Well Defined Statement
-- statement:
--   Definitions and structural lemmas for Local Stable Orbital Integrals Well Defined Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LocalStableOrbitalIntegralsWellDefinedStatement.lean

import Mathlib
import Definitions.hex_6c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalStableOrbitalIntegralsWellDefined
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix


