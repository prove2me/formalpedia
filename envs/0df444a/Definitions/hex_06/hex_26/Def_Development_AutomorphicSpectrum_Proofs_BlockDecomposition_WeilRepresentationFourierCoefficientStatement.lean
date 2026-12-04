-- Prove2me | Definitions.hex_06.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilRepresentationFourierCoefficientStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilRepresentationFourierCoefficientStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T16:32:55.169051+00:00
-- url     : https://prove2.me/theorems/06265053-80d7-5a11-b8bf-8a187a089bc9
-- title:
--   Weil Representation Fourier Coefficient Statement
-- statement:
--   Definitions and structural lemmas for Weil Representation Fourier Coefficient Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilRepresentationFourierCoefficientStatement.lean

import Mathlib
import Definitions.hex_59.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilRepresentationFourierCoefficient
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


