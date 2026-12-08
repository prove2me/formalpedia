-- Prove2me | Definitions.hex_91.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsValueAdelicProductFormulaStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsValueAdelicProductFormulaStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T06:44:03.639828+00:00
-- url     : https://prove2.me/theorems/911f5d65-8c4b-50ad-8c58-95b3e632983e
-- title:
--   Abs Value Adelic Product Formula Statement
-- statement:
--   Definitions and structural lemmas for Abs Value Adelic Product Formula Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsValueAdelicProductFormulaStatement.lean

import Mathlib
import Definitions.hex_c3.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsValueAdelicProductFormula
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


