-- Prove2me | Definitions.hex_dc.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearPreservesBoxMembershipStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearPreservesBoxMembershipStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T08:28:47.162886+00:00
-- url     : https://prove2.me/theorems/dc2d2284-e071-57c6-b62e-6b88bf310076
-- title:
--   Shear Preserves Box Membership Statement
-- statement:
--   Definitions and structural lemmas for Shear Preserves Box Membership Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ShearPreservesBoxMembershipStatement.lean

import Mathlib
import Definitions.hex_4d.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearPreservesBoxMembership
import Definitions.hex_a6.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZSeg GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.CompanionTheory.MirFourier GlobalTheory.CompanionTheory.BZOnto.PerpSmall ValuativeRel Zc
open scoped Topology
open GlobalTheory.CompanionTheory.MirPair


