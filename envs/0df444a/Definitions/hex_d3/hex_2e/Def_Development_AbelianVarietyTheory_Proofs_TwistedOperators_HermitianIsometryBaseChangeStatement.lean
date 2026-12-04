-- Prove2me | Definitions.hex_d3.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianIsometryBaseChangeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianIsometryBaseChangeStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T14:20:31.021319+00:00
-- url     : https://prove2.me/theorems/d32ec7a5-b559-5943-b089-d115ab8d2395
-- title:
--   Hermitian Isometry Base Change Statement
-- statement:
--   Definitions and structural lemmas for Hermitian Isometry Base Change Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermitianIsometryBaseChangeStatement.lean

import Mathlib
import Definitions.hex_af.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianIsometryBaseChange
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


