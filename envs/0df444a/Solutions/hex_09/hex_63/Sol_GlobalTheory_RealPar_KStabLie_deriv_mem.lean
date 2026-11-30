-- Prove2me | solution 1 for GlobalTheory.RealPar.KStabLie.deriv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:32:44.23283+00:00
-- url     : https://prove2.me/submissions/c72fc3a6-a4eb-4a54-8d97-404ac072e90e

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_IsotypicSignedParameters
import Definitions.hex_28.hex_14.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsBlockOrd
import Definitions.hex_c8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FiniteDimKStableSubspaceKFiniteLie

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.RealPar Matrix MeasureTheory
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.RealPar GlobalTheory.RealPar.KStabLie
variable {p q n : ℕ}
namespace GlobalTheory.RealPar.KStabLie
theorem _root_.solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (S : Submodule ℂ H)
    [FiniteDimensional ℂ S] {f : ℝ → H} {y : H} (hf : HasDerivAt f y 0) (hS : ∀ t, f t ∈ S) : y ∈ S := by
  have hc : IsClosed (S : Set H) := S.closed_of_finiteDimensional
  refine hc.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.1 hf) (Filter.Eventually.of_forall fun t => ?_)
  rw [slope_def_module]
  exact S.smul_of_tower_mem _ (S.sub_mem (hS t) (hS 0))
end GlobalTheory.RealPar.KStabLie
