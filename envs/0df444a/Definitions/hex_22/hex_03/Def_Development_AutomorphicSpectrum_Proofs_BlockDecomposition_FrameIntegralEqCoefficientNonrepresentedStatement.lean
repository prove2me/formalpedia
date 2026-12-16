-- Prove2me | Definitions.hex_22.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameIntegralEqCoefficientNonrepresentedStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameIntegralEqCoefficientNonrepresentedStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:21:02.673826+00:00
-- url     : https://prove2.me/theorems/22034036-3e87-5f52-98e2-1606bfc05319
-- title:
--   Frame Integral Eq Coefficient Nonrepresented Statement
-- statement:
--   Definitions and structural lemmas for Frame Integral Eq Coefficient Nonrepresented Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FrameIntegralEqCoefficientNonrepresentedStatement.lean

import Mathlib
import Definitions.hex_bc.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameIntegralEqCoefficientNonrepresented
import Definitions.hex_72.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsBlockNFZeroOne
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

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


