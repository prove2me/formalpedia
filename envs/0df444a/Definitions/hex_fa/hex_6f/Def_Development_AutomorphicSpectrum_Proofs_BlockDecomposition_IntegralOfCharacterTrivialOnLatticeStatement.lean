-- Prove2me | Definitions.hex_fa.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOfCharacterTrivialOnLatticeStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOfCharacterTrivialOnLatticeStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-08T02:24:07.672147+00:00
-- url     : https://prove2.me/theorems/fa6f28ea-a98a-5eda-9fd7-0e119542497d
-- title:
--   Integral Of Character Trivial On Lattice Statement
-- statement:
--   Definitions and structural lemmas for Integral Of Character Trivial On Lattice Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralOfCharacterTrivialOnLatticeStatement.lean

import Mathlib
import Definitions.hex_c2.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOfCharacterTrivialOnLattice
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


