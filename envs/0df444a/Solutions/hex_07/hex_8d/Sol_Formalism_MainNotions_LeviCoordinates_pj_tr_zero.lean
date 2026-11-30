-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.pj_tr_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:20:24.192134+00:00
-- url     : https://prove2.me/submissions/9bd74b6c-e4f7-4766-a16b-b6340e050cb3

import Definitions.hex_b0.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjFdegAllPos
import Definitions.hex_e3.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjTrInnerPure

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
variable (X : CData) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A)
include hX
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (z : X.Hs) (h : ∀ y, ⟪X.tens y, z⟫_ℂ = 0) : z = 0 := by
  refine hX.2.1.2.2.1.2.2.eq_zero_of_inner_right ℂ fun u hu => ?_
  have hle : Submodule.span ℂ (Set.range X.tens) ≤ (Submodule.span ℂ {z})ᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.2 (h y)
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.1 (hle hu)
end Formalism.MainNotions.LeviCoordinates
