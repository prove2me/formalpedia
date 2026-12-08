-- Prove2me | Definitions.hex_1b.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalImageOfUnipotentElementStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalImageOfUnipotentElementStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-08T02:27:53.272395+00:00
-- url     : https://prove2.me/theorems/1b604b51-431b-5da6-a0a3-2bfeb0cda1c6
-- title:
--   Local Image Of Unipotent Element Statement
-- statement:
--   Definitions and structural lemmas for Local Image Of Unipotent Element Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalImageOfUnipotentElementStatement.lean

import Mathlib
import Definitions.hex_0d.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalImageOfUnipotentElement
import Definitions.hex_aa.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KvFintype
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
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open GlobalTheory.CompanionTheory.Jp
attribute [local instance] Formalism.BasicNotions.Host.cmStar


