-- Prove2me | Definitions.hex_da.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalInnerProductLeftIntegralStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalInnerProductLeftIntegralStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:12:11.484641+00:00
-- url     : https://prove2.me/theorems/da257fb1-a366-5cc3-88b7-4896f1f60d22
-- title:
--   Local Inner Product Left Integral Statement
-- statement:
--   Definitions and structural lemmas for Local Inner Product Left Integral Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalInnerProductLeftIntegralStatement.lean

import Mathlib
import Definitions.hex_73.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalInnerProductLeftIntegral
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


