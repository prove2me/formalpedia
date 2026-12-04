-- Prove2me | Definitions.hex_88.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBruhatDecompositionStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBruhatDecompositionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T16:02:23.556591+00:00
-- url     : https://prove2.me/theorems/88bb0a3d-cdb8-5fad-8e3d-895b36fc0c96
-- title:
--   Eisenstein Bruhat Decomposition Statement
-- statement:
--   Definitions and structural lemmas for Eisenstein Bruhat Decomposition Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinBruhatDecompositionStatement.lean

import Mathlib
import Definitions.hex_b1.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBruhatDecomposition
import Definitions.hex_46.hex_da.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_EisCellsDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.EC
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar


