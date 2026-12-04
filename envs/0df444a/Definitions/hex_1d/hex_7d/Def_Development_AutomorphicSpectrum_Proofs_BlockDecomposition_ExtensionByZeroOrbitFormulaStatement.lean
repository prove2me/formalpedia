-- Prove2me | Definitions.hex_1d.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExtensionByZeroOrbitFormulaStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExtensionByZeroOrbitFormulaStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T17:06:41.68497+00:00
-- url     : https://prove2.me/theorems/1d7df272-d8ae-5722-9367-00559fdd3288
-- title:
--   Extension By Zero Orbit Formula Statement
-- statement:
--   Definitions and structural lemmas for Extension By Zero Orbit Formula Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExtensionByZeroOrbitFormulaStatement.lean

import Mathlib
import Definitions.hex_8b.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExtensionByZeroOrbitFormula
import Definitions.hex_eb.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SigmaFiniteParameterProductMeasure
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
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open GlobalTheory.CompanionTheory.ColumnSplitting
attribute [local instance] Formalism.BasicNotions.Host.cmStar


