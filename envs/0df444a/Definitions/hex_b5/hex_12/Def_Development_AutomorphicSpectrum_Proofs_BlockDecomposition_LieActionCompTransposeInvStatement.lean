-- Prove2me | Definitions.hex_b5.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieActionCompTransposeInvStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieActionCompTransposeInvStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T16:13:30.694419+00:00
-- url     : https://prove2.me/theorems/b512aa9d-326c-5ba2-beaf-9f48fdaffdba
-- title:
--   Lie Action Comp Transpose Inv Statement
-- statement:
--   Definitions and structural lemmas for Lie Action Comp Transpose Inv Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LieActionCompTransposeInvStatement.lean

import Mathlib
import Definitions.hex_cf.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieActionCompTransposeInv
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


