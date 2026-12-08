-- Prove2me | Definitions.hex_ac.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankResidueLeRankGenericStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankResidueLeRankGenericStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T02:25:43.786753+00:00
-- url     : https://prove2.me/theorems/ac42b542-7c09-5518-b584-fd2115a66f8c
-- title:
--   Rank Residue Le Rank Generic Statement
-- statement:
--   Definitions and structural lemmas for Rank Residue Le Rank Generic Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankResidueLeRankGenericStatement.lean

import Mathlib
import Definitions.hex_51.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankResidueLeRankGeneric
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


