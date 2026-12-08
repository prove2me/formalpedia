-- Prove2me | Definitions.hex_fc.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaIntegralLeFundamentalSetStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaIntegralLeFundamentalSetStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-08T01:03:37.246487+00:00
-- url     : https://prove2.me/theorems/fc525b58-ff06-50f0-9fd9-dadb622b1afe
-- title:
--   Theta Integral Le Fundamental Set Statement
-- statement:
--   Definitions and structural lemmas for Theta Integral Le Fundamental Set Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaIntegralLeFundamentalSetStatement.lean

import Mathlib
import Definitions.hex_81.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaIntegralLeFundamentalSet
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


