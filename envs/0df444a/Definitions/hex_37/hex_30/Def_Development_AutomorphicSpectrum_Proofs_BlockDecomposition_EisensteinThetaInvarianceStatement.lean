-- Prove2me | Definitions.hex_37.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinThetaInvarianceStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinThetaInvarianceStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T06:57:58.971835+00:00
-- url     : https://prove2.me/theorems/3730186b-9fa8-562a-90f8-379e57764504
-- title:
--   Eisenstein Theta Invariance Statement
-- statement:
--   Definitions and structural lemmas for Eisenstein Theta Invariance Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinThetaInvarianceStatement.lean

import Mathlib
import Definitions.hex_26.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinThetaInvariance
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


