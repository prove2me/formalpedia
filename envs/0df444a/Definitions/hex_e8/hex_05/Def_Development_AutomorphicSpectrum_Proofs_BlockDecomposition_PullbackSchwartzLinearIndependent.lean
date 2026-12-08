-- Prove2me | Definitions.hex_e8.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullbackSchwartzLinearIndependent
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullbackSchwartzLinearIndependent
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-08T00:56:48.568185+00:00
-- url     : https://prove2.me/theorems/e8050051-2745-58d6-bea1-aaea63e9246d
-- title:
--   Pullback Schwartz Linear Independent
-- statement:
--   Definitions and structural lemmas for Pullback Schwartz Linear Independent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PullbackSchwartzLinearIndependent.lean

import Mathlib
import Definitions.hex_09.hex_5e.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_PullSchLI
import Definitions.hex_57.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSchwartzBruhatIffMemAdelicMatrixSchwartzSpace
import Definitions.hex_1b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LatHatOpenAndContinuous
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
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.CompanionTheory.PullSch
def mulR (D : D7) (m : ℕ) {r n : ℕ} (C : Mx D r n) : Mx D m r →+ Mx D m n where
  toFun y := y * C
  map_zero' := Matrix.zero_mul _
  map_add' a b := Matrix.add_mul a b C
end GlobalTheory.CompanionTheory.PullSch


