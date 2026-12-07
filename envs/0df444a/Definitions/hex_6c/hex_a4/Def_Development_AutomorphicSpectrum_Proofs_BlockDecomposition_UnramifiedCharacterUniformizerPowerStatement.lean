-- Prove2me | Definitions.hex_6c.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedCharacterUniformizerPowerStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedCharacterUniformizerPowerStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:14:44.795908+00:00
-- url     : https://prove2.me/theorems/6ca41c75-cbe3-55ed-9185-f0c72ffa3805
-- title:
--   Unramified Character Uniformizer Power Statement
-- statement:
--   Definitions and structural lemmas for Unramified Character Uniformizer Power Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedCharacterUniformizerPowerStatement.lean

import Mathlib
import Definitions.hex_8b.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedCharacterUniformizerPower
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
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.LFUDom


