-- Prove2me | Definitions.hex_69.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzHeisLine
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzHeisLine
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T17:08:44.584437+00:00
-- url     : https://prove2.me/theorems/69f9a613-7063-5983-a143-9817951579dc
-- title:
--   Schwartz Heis Line
-- statement:
--   Definitions and structural lemmas for Schwartz Heis Line, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzHeisLine.lean

import Mathlib
import Definitions.hex_66.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Moderate
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints GlobalTheory.SquareComm GlobalTheory.CompanionTheory.AgreeO GlobalTheory.CompanionTheory.AgreeO.Sys
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.CompanionTheory.AgreeO.Sys.HeisD
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (evI realAd At tens Rest IsStd SInf)
open GlobalTheory.WeilM (schr)
open scoped SchwartzMap LineDeriv
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
def linForm (B : κ → mixedEmbedding.mixedSpace F) : (κ → mixedEmbedding.mixedSpace F) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (∑ i, (Algebra.trace ℝ (mixedEmbedding.mixedSpace F)) ∘ₗ (LinearMap.mulRight ℝ (B i)) ∘ₗ
      (LinearMap.proj i : (κ → mixedEmbedding.mixedSpace F) →ₗ[ℝ] mixedEmbedding.mixedSpace F))
end GlobalTheory.CompanionTheory.AgreeO.Sys.HeisD
namespace GlobalTheory.CompanionTheory.AgreeO.Sys
end GlobalTheory.CompanionTheory.AgreeO.Sys
end


