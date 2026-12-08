-- Prove2me | Definitions.hex_d7.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianBlockDiagonalNormalFormStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianBlockDiagonalNormalFormStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T01:10:11.682029+00:00
-- url     : https://prove2.me/theorems/d7a08def-00b3-51ef-8b8f-97542b28f8ab
-- title:
--   Hermitian Block Diagonal Normal Form Statement
-- statement:
--   Definitions and structural lemmas for Hermitian Block Diagonal Normal Form Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianBlockDiagonalNormalFormStatement.lean

import Mathlib
import Definitions.hex_e7.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianBlockDiagonalNormalForm
import Mathlib
import Definitions.hex_51.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeanTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn GlobalTheory.StdUnn.Model PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw GlobalTheory.CompanionTheory.PcFc


