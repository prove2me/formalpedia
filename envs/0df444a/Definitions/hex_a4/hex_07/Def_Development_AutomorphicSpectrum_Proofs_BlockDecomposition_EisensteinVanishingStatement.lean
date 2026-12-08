-- Prove2me | Definitions.hex_a4.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinVanishingStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinVanishingStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T04:15:45.500229+00:00
-- url     : https://prove2.me/theorems/a4072b37-047b-55d8-bdb4-41f49911962c
-- title:
--   Eisenstein Vanishing Statement
-- statement:
--   Definitions and structural lemmas for Eisenstein Vanishing Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinVanishingStatement.lean

import Mathlib
import Definitions.hex_64.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinVanishing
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


