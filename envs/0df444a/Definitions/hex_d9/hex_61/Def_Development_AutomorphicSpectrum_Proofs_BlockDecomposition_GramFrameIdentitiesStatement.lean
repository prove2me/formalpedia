-- Prove2me | Definitions.hex_d9.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GramFrameIdentitiesStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GramFrameIdentitiesStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T17:02:59.716175+00:00
-- url     : https://prove2.me/theorems/d961b56b-afb2-5ff8-8600-db895ae76376
-- title:
--   Gram Frame Identities Statement
-- statement:
--   Definitions and structural lemmas for Gram Frame Identities Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GramFrameIdentitiesStatement.lean

import Mathlib
import Definitions.hex_8d.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GramFrameIdentities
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


