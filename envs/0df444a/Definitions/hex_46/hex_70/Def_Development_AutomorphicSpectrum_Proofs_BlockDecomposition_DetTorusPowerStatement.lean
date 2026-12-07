-- Prove2me | Definitions.hex_46.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetTorusPowerStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetTorusPowerStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:11:12.346756+00:00
-- url     : https://prove2.me/theorems/46704a80-9aa4-56c3-963c-df0dcb9d24d2
-- title:
--   Det Torus Power Statement
-- statement:
--   Definitions and structural lemmas for Det Torus Power Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetTorusPowerStatement.lean

import Mathlib
import Definitions.hex_b6.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetTorusPower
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


