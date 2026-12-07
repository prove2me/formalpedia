-- Prove2me | Definitions.hex_e2.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTransformPropertiesStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTransformPropertiesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:21:13.296069+00:00
-- url     : https://prove2.me/theorems/e2edf2d4-1c71-50b8-87a2-61dc4660a064
-- title:
--   Whittaker Transform Properties Statement
-- statement:
--   Definitions and structural lemmas for Whittaker Transform Properties Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerTransformPropertiesStatement.lean

import Mathlib
import Definitions.hex_8f.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTransformProperties
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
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
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal


