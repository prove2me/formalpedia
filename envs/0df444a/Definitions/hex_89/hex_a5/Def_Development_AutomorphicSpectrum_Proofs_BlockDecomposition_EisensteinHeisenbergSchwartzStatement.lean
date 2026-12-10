-- Prove2me | Definitions.hex_89.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinHeisenbergSchwartzStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinHeisenbergSchwartzStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T08:41:58.696719+00:00
-- url     : https://prove2.me/theorems/89a5e740-f97d-5fa0-b950-75fa856e1303
-- title:
--   Eisenstein Heisenberg Schwartz Statement
-- statement:
--   Definitions and structural lemmas for Eisenstein Heisenberg Schwartz Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinHeisenbergSchwartzStatement.lean

import Mathlib
import Definitions.hex_30.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinHeisenbergSchwartz
import Definitions.hex_cf.hex_52.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_HeisSch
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


