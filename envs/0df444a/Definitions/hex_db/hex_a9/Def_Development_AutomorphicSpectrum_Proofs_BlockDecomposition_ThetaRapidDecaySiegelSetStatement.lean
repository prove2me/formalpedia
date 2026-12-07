-- Prove2me | Definitions.hex_db.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaRapidDecaySiegelSetStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaRapidDecaySiegelSetStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:54:48.941487+00:00
-- url     : https://prove2.me/theorems/dba97b47-c696-5599-b8c2-b3c3555dfcb8
-- title:
--   Theta Rapid Decay Siegel Set Statement
-- statement:
--   Definitions and structural lemmas for Theta Rapid Decay Siegel Set Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaRapidDecaySiegelSetStatement.lean

import Mathlib
import Definitions.hex_1c.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaRapidDecaySiegelSet
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_71.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralSiegelConeInvModulusLtTopWeilStatement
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
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.SiegelFormula
attribute [local instance] Formalism.BasicNotions.Host.cmStar


