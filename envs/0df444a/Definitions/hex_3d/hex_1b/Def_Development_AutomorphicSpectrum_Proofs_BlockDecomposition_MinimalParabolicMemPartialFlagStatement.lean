-- Prove2me | Definitions.hex_3d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinimalParabolicMemPartialFlagStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinimalParabolicMemPartialFlagStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T22:51:56.505577+00:00
-- url     : https://prove2.me/theorems/3d1ba567-caab-5d3d-a95e-59b6b03f54e4
-- title:
--   Minimal Parabolic Mem Partial Flag Statement
-- statement:
--   Definitions and structural lemmas for Minimal Parabolic Mem Partial Flag Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MinimalParabolicMemPartialFlagStatement.lean

import Mathlib
import Definitions.hex_ce.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinimalParabolicMemPartialFlag
import Definitions.hex_72.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodConstOfAniso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RapidDecay
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal Topology


