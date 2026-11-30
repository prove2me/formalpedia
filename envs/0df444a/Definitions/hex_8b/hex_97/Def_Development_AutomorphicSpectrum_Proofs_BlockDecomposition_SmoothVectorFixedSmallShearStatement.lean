-- Prove2me | Definitions.hex_8b.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothVectorFixedSmallShearStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothVectorFixedSmallShearStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T08:34:40.536727+00:00
-- url     : https://prove2.me/theorems/8b97a304-ac36-5127-8756-9bf0d26dbc0a
-- title:
--   Smooth Vector Fixed Small Shear Statement
-- statement:
--   Definitions and structural lemmas for Smooth Vector Fixed Small Shear Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothVectorFixedSmallShearStatement.lean

import Mathlib
import Definitions.hex_25.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothVectorFixedSmallShear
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


