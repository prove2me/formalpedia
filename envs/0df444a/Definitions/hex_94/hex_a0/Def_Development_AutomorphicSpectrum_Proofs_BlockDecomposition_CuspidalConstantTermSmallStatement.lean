-- Prove2me | Definitions.hex_94.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalConstantTermSmallStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalConstantTermSmallStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T22:52:55.228479+00:00
-- url     : https://prove2.me/theorems/94a092b6-d5e8-51ab-9782-6cf50235ee05
-- title:
--   Cuspidal Constant Term Small Statement
-- statement:
--   Definitions and structural lemmas for Cuspidal Constant Term Small Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalConstantTermSmallStatement.lean

import Mathlib
import Definitions.hex_dc.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalConstantTermSmall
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


