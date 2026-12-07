-- Prove2me | Definitions.hex_85.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpanSetEqLatticePreimageStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpanSetEqLatticePreimageStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T16:12:31.456285+00:00
-- url     : https://prove2.me/theorems/850a9d99-bf1d-50bd-a70c-92be51647501
-- title:
--   Span Set Eq Lattice Preimage Statement
-- statement:
--   Definitions and structural lemmas for Span Set Eq Lattice Preimage Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SpanSetEqLatticePreimageStatement.lean

import Mathlib
import Definitions.hex_89.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpanSetEqLatticePreimage
import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel


