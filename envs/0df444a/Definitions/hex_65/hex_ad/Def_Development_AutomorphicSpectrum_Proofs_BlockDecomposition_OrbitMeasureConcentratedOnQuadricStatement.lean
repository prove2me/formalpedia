-- Prove2me | Definitions.hex_65.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrbitMeasureConcentratedOnQuadricStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrbitMeasureConcentratedOnQuadricStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T17:02:14.405419+00:00
-- url     : https://prove2.me/theorems/65ad1657-fce0-5c1c-8ef2-1a082f4a4775
-- title:
--   Orbit Measure Concentrated On Quadric Statement
-- statement:
--   Definitions and structural lemmas for Orbit Measure Concentrated On Quadric Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OrbitMeasureConcentratedOnQuadricStatement.lean

import Mathlib
import Definitions.hex_dd.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrbitMeasureConcentratedOnQuadric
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


