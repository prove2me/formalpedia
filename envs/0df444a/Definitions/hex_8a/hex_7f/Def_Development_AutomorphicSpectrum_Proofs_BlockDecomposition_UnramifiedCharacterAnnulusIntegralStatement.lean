-- Prove2me | Definitions.hex_8a.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedCharacterAnnulusIntegralStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedCharacterAnnulusIntegralStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T16:09:49.894239+00:00
-- url     : https://prove2.me/theorems/8a7f12ce-55e2-5f4e-9ffa-d6966ca710af
-- title:
--   Unramified Character Annulus Integral Statement
-- statement:
--   Definitions and structural lemmas for Unramified Character Annulus Integral Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedCharacterAnnulusIntegralStatement.lean

import Mathlib
import Definitions.hex_57.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedCharacterAnnulusIntegral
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


