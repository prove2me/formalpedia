-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.pj_Q_smul1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:20:09.326592+00:00
-- url     : https://prove2.me/submissions/4a1ff3fd-3f4b-4dfa-91b3-35ba45398ae6

import Definitions.hex_b0.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjFdegAllPos
import Definitions.hex_31.hex_c9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_SchurRelationAddSecond
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
variable {G : Type} [MeasurableSpace G] (μ : Measure G) {Hs : Type} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
  (σ : G → (Hs →L[ℂ] Hs)) (d : ℝ)
variable {μ σ d}
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution {x y x' y' : Hs} (a : ℂ) (h1 : pj_Q μ σ d x y x' y') : pj_Q μ σ d (a • x) y x' y' := by
  have e : (fun g => ⟪y, σ g (a • x)⟫_ℂ * star ⟪y', σ g x'⟫_ℂ) =
      fun g => a * (⟪y, σ g x⟫_ℂ * star ⟪y', σ g x'⟫_ℂ) := by
    funext g
    rw [map_smul, inner_smul_right, mul_assoc]
  unfold pj_Q
  rw [e]
  refine ⟨h1.1.const_mul a, ?_⟩
  rw [integral_const_mul, h1.2, inner_smul_right]
  ring
end Formalism.MainNotions.LeviCoordinates
