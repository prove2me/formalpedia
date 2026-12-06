-- Prove2me | Definitions.hex_ce.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsScalarOfCommuteSchrodingerOperators
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsScalarOfCommuteSchrodingerOperators
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:08:38.234705+00:00
-- url     : https://prove2.me/theorems/ce90afe3-c6a9-50d7-b2ff-3f77571452b1
-- title:
--   Exists Scalar Of Commute Schrodinger Operators
-- statement:
--   Definitions and structural lemmas for Exists Scalar Of Commute Schrodinger Operators, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsScalarOfCommuteSchrodingerOperators.lean

import Mathlib
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_29.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSchwartzTranslate
import Definitions.hex_a7.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivedActionIntertwinesOfGroupStatement
import Definitions.hex_a6.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzEqGaussianOfFderivAddEqZeroStatement
import Definitions.hex_1f.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfOrthogonalSchrodingerGaussianStatement
import Definitions.hex_de.hex_84.Def_GroundTheory_GlobalFields_TateThesis_GaussianSchwartz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex
open scoped SchwartzMap Matrix Real RealInnerProductSpace
namespace GlobalTheory.RealWeil
end GlobalTheory.RealWeil


