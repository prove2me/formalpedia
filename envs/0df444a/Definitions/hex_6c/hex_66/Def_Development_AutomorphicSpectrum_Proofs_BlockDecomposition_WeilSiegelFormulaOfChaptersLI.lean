-- Prove2me | Definitions.hex_6c.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilSiegelFormulaOfChaptersLI
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilSiegelFormulaOfChaptersLI
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T15:16:15.412888+00:00
-- url     : https://prove2.me/theorems/6c66bbc4-9b9a-575b-91ab-4b40bdb6750d
-- title:
--   Weil Siegel Formula Of Chapters LI
-- statement:
--   Definitions and structural lemmas for Weil Siegel Formula Of Chapters LI, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilSiegelFormulaOfChaptersLI.lean

import Definitions.hex_09.hex_5e.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_PullSchLI
import Definitions.hex_ed.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsThetaIntLtTopOfEqZero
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
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompanionTheory.SiegelAssemblyLI
open GlobalTheory.CompanionTheory.SiegelAssembly
end GlobalTheory.CompanionTheory.SiegelAssemblyLI


