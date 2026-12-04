-- Prove2me | Definitions.hex_d8.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNormClassOfRationalIsometryTraceFormStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNormClassOfRationalIsometryTraceFormStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T23:46:20.988772+00:00
-- url     : https://prove2.me/theorems/d8ed31e4-e08a-5313-8a2b-6e7c96ac34e1
-- title:
--   Exists Norm Class Of Rational Isometry Trace Form Statement
-- statement:
--   Definitions and structural lemmas for Exists Norm Class Of Rational Isometry Trace Form Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsNormClassOfRationalIsometryTraceFormStatement.lean

import Mathlib
import Definitions.hex_5e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNormClassOfRationalIsometryTraceForm
import Mathlib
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


