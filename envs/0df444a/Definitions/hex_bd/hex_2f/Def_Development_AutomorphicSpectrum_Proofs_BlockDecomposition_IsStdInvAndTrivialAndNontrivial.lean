-- Prove2me | Definitions.hex_bd.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsStdInvAndTrivialAndNontrivial
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsStdInvAndTrivialAndNontrivial
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:22:31.691895+00:00
-- url     : https://prove2.me/theorems/bd2f0028-d71e-5e27-b825-0fbccef9d15a
-- title:
--   Is Std Inv And Trivial And Nontrivial
-- statement:
--   Definitions and structural lemmas for Is Std Inv And Trivial And Nontrivial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsStdInvAndTrivialAndNontrivial.lean

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_e0.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalFirst
import Definitions.hex_45.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AddCharConductorInv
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
noncomputable section
namespace GlobalTheory.CompanionTheory.StdAddChar
end GlobalTheory.CompanionTheory.StdAddChar


