-- Prove2me | Definitions.hex_a2.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameIntegralCongruenceInvariantStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameIntegralCongruenceInvariantStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T15:32:18.552029+00:00
-- url     : https://prove2.me/theorems/a27bca82-f94e-5246-8fd8-c5a90fe17e42
-- title:
--   Frame Integral Congruence Invariant Statement
-- statement:
--   Definitions and structural lemmas for Frame Integral Congruence Invariant Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FrameIntegralCongruenceInvariantStatement.lean

import Mathlib
import Definitions.hex_b6.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameIntegralCongruenceInvariant
import Definitions.hex_72.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsBlockNFZeroOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar


