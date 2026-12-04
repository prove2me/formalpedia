-- Prove2me | Definitions.hex_a2.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinCoefficientBlockUnfoldingStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinCoefficientBlockUnfoldingStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T16:50:42.611119+00:00
-- url     : https://prove2.me/theorems/a2bfdc11-3413-5a71-9be6-0ff1e01e768c
-- title:
--   Eisenstein Coefficient Block Unfolding Statement
-- statement:
--   Definitions and structural lemmas for Eisenstein Coefficient Block Unfolding Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinCoefficientBlockUnfoldingStatement.lean

import Mathlib
import Definitions.hex_55.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinCoefficientBlockUnfolding
import Definitions.hex_af.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColJoinColLColR
import Definitions.hex_27.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterIntegralOrthogonalityStatement
import Definitions.hex_2c.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodizationIntegralUnfoldingStatement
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
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.EC GlobalTheory.CompanionTheory.EisUnfold
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar


