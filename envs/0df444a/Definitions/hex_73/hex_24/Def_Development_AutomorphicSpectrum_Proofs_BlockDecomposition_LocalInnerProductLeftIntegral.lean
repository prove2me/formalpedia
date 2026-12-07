-- Prove2me | Definitions.hex_73.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalInnerProductLeftIntegral
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalInnerProductLeftIntegral
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:50.206934+00:00
-- url     : https://prove2.me/theorems/7324c8c5-a5ec-50df-a636-683ec2fb06d0
-- title:
--   Local Inner Product Left Integral
-- statement:
--   Definitions and structural lemmas for Local Inner Product Left Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalInnerProductLeftIntegral.lean

import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.LFUDom
namespace GlobalTheory.CompanionTheory.LFUDom
end GlobalTheory.CompanionTheory.LFUDom


