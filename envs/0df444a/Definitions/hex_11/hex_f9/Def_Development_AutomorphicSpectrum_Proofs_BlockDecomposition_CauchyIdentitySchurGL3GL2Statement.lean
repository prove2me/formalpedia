-- Prove2me | Definitions.hex_11.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CauchyIdentitySchurGL3GL2Statement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CauchyIdentitySchurGL3GL2Statement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:49:33.292484+00:00
-- url     : https://prove2.me/theorems/11f93f45-f474-51f5-8a59-9ec4593651c9
-- title:
--   Cauchy Identity Schur GL3 GL2 Statement
-- statement:
--   Definitions and structural lemmas for Cauchy Identity Schur GL3 GL2 Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CauchyIdentitySchurGL3GL2Statement.lean

import Mathlib
import Definitions.hex_10.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CauchyIdentitySchurGL3GL2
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


