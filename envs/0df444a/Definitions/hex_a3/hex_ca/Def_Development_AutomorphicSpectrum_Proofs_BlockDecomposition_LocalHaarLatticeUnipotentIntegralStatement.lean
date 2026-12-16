-- Prove2me | Definitions.hex_a3.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHaarLatticeUnipotentIntegralStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHaarLatticeUnipotentIntegralStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:05:34.415721+00:00
-- url     : https://prove2.me/theorems/a3ca8f29-f88a-5ce6-b955-c99d8b926f17
-- title:
--   Local Haar Lattice Unipotent Integral Statement
-- statement:
--   Definitions and structural lemmas for Local Haar Lattice Unipotent Integral Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalHaarLatticeUnipotentIntegralStatement.lean

import Mathlib
import Definitions.hex_13.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHaarLatticeUnipotentIntegral
import Mathlib
import Definitions.hex_54.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjOne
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
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.IwaAd PositivityTheory.PfSWUS GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.MM


