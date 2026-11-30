-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.schur_relation_add_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:20:32.547136+00:00
-- url     : https://prove2.me/submissions/7b8ab368-4a35-4713-b50c-6731949aa4e0

import Definitions.hex_b0.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjFdegAllPos
import Definitions.hex_31.hex_c9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_SchurRelationAddSecond
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add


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
theorem _root_.solution {x1 x2 y x' y' : Hs} (h1 : pj_Q μ σ d x1 y x' y') (h2 : pj_Q μ σ d x2 y x' y') :
    pj_Q μ σ d (x1 + x2) y x' y' := by
  have e : (fun g => ⟪y, σ g (x1 + x2)⟫_ℂ * star ⟪y', σ g x'⟫_ℂ) =
      fun g => ⟪y, σ g x1⟫_ℂ * star ⟪y', σ g x'⟫_ℂ + ⟪y, σ g x2⟫_ℂ * star ⟪y', σ g x'⟫_ℂ := by
    funext g
    rw [map_add, inner_add_right, add_mul]
  unfold pj_Q
  rw [e]
  refine ⟨h1.1.add h2.1, ?_⟩
  rw [integral_add h1.1 h2.1, h1.2, h2.2, inner_add_right]
  ring
end Formalism.MainNotions.LeviCoordinates
