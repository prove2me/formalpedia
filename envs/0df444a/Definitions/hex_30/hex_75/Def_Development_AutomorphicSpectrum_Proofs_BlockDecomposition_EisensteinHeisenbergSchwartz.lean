-- Prove2me | Definitions.hex_30.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinHeisenbergSchwartz
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinHeisenbergSchwartz
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T06:45:12.773184+00:00
-- url     : https://prove2.me/theorems/30754bd8-6540-5362-b0fb-fdca181cc632
-- title:
--   Eisenstein Heisenberg Schwartz
-- statement:
--   Definitions and structural lemmas for Eisenstein Heisenberg Schwartz, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinHeisenbergSchwartz.lean

import Mathlib
import Definitions.hex_cf.hex_52.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_HeisSch
import Definitions.hex_c2.hex_21.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_WeilSiegelFormula_WeilSiegelSchwartz_EcHeisSch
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
namespace GlobalTheory.CompanionTheory.HeisSchwartz
end GlobalTheory.CompanionTheory.HeisSchwartz


