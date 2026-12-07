-- Prove2me | Definitions.hex_1c.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedRankinSelbergEqLFactorStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedRankinSelbergEqLFactorStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:49:03.577491+00:00
-- url     : https://prove2.me/theorems/1cfd3cd3-0bc7-5d57-950b-690f9d4b08dd
-- title:
--   Unramified Rankin Selberg Eq LFactor Statement
-- statement:
--   Definitions and structural lemmas for Unramified Rankin Selberg Eq LFactor Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedRankinSelbergEqLFactorStatement.lean

import Mathlib
import Definitions.hex_45.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedRankinSelbergEqLFactor
import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_ec.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_CauchyVariationInequality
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


