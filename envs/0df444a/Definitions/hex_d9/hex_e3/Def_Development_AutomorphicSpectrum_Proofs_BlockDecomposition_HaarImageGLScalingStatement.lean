-- Prove2me | Definitions.hex_d9.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarImageGLScalingStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarImageGLScalingStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T06:59:55.206591+00:00
-- url     : https://prove2.me/theorems/d9e348cb-a81b-5960-91be-a6ddd981cea9
-- title:
--   Haar Image GLScaling Statement
-- statement:
--   Definitions and structural lemmas for Haar Image GLScaling Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HaarImageGLScalingStatement.lean

import Mathlib
import Definitions.hex_10.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarImageGLScaling
import Mathlib
import Definitions.hex_54.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjOne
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


