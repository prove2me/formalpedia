-- Prove2me | Definitions.hex_c3.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralRightCosetDecomposition
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralRightCosetDecomposition
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:08:20.660871+00:00
-- url     : https://prove2.me/theorems/c3fb13f0-da58-5eae-9f81-cb668a935ab3
-- title:
--   Integral Right Coset Decomposition
-- statement:
--   Definitions and structural lemmas for Integral Right Coset Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralRightCosetDecomposition.lean

import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Definitions.hex_29.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegralSumCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.LFUDom
namespace GlobalTheory.CompanionTheory.LFUDom
end GlobalTheory.CompanionTheory.LFUDom


