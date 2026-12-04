-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CFin.Ratio.ext_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:18:30.830567+00:00
-- url     : https://prove2.me/submissions/65cfa772-b6e0-4ee1-bef9-3a407e9b54b1

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_3e.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabUpTo
import Definitions.hex_a4.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeepConeWeightRatioBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.CompanionTheory.CFin
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CFin GlobalTheory.CompanionTheory.CFin.Ratio
variable {r : ℕ} {c t₁ : ℝ} {t : Fin r → ℝ}
namespace GlobalTheory.CompanionTheory.CFin.Ratio
theorem _root_.solution (ht : t ∈ cone r c) (n : ℕ) : 0 < ext t n := by
  unfold ext; split_ifs with h
  · exact ht.1 _
  · exact one_pos
end GlobalTheory.CompanionTheory.CFin.Ratio
