-- Prove2me | Definitions.hex_8c.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaFourierCoefficientWeylIntegralStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaFourierCoefficientWeylIntegralStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T16:31:38.725542+00:00
-- url     : https://prove2.me/theorems/8c7dc1a3-481b-57bf-9e3a-7cc25e4d0cbc
-- title:
--   Theta Fourier Coefficient Weyl Integral Statement
-- statement:
--   Definitions and structural lemmas for Theta Fourier Coefficient Weyl Integral Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaFourierCoefficientWeylIntegralStatement.lean

import Mathlib
import Definitions.hex_b5.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaFourierCoefficientWeylIntegral
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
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
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
attribute [local instance] Formalism.BasicNotions.Host.cmStar


