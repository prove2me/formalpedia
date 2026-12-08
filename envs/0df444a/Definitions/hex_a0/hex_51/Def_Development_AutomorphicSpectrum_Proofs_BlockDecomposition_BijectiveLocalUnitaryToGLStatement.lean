-- Prove2me | Definitions.hex_a0.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BijectiveLocalUnitaryToGLStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BijectiveLocalUnitaryToGLStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T02:29:10.322754+00:00
-- url     : https://prove2.me/theorems/a0514b13-ed79-5a44-941c-1499cd5762f3
-- title:
--   Bijective Local Unitary To GLStatement
-- statement:
--   Definitions and structural lemmas for Bijective Local Unitary To GLStatement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BijectiveLocalUnitaryToGLStatement.lean

import Mathlib
import Definitions.hex_9c.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BijectiveLocalUnitaryToGL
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


