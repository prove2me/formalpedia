-- Prove2me | Definitions.hex_13.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetRowRepStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetRowRepStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:12:49.176111+00:00
-- url     : https://prove2.me/theorems/1341b76c-9463-5db8-a97a-bc2e654e62d4
-- title:
--   Det Row Rep Statement
-- statement:
--   Definitions and structural lemmas for Det Row Rep Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetRowRepStatement.lean

import Mathlib
import Definitions.hex_b9.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetRowRep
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


