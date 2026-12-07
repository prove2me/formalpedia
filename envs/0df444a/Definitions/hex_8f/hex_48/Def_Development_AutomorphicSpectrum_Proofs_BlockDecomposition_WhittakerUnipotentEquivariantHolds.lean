-- Prove2me | Definitions.hex_8f.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerUnipotentEquivariantHolds
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerUnipotentEquivariantHolds
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:58.030004+00:00
-- url     : https://prove2.me/theorems/8f48f2a7-f1b4-5b35-9822-217d52049225
-- title:
--   Whittaker Unipotent Equivariant Holds
-- statement:
--   Definitions and structural lemmas for Whittaker Unipotent Equivariant Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerUnipotentEquivariantHolds.lean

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
namespace GlobalTheory.CompanionTheory.LFUDom
end GlobalTheory.CompanionTheory.LFUDom


