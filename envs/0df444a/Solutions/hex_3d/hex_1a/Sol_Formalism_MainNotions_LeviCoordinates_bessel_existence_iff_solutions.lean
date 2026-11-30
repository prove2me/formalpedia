-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.bessel_existence_iff_solutions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:14:17.388137+00:00
-- url     : https://prove2.me/submissions/03cb86b5-a162-4e73-bb94-ed0487cbaafc

import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_e1.hex_d7.Def_Formalism_FlagUnipotentLattices_ThirdHeightFromSecond
import Definitions.hex_d0.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_BesselExistenceUniformOfFacts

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
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
attribute [instance] BData.hN BData.hI BData.hC BData.vN BData.vI BData.vF
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (D : Formalism.BasicNotions.D7) (C : ℝ) :
    Conclusion2 D C ↔ ∀ X : BData, X.Hyp → GapC C X.k X.r X.b → ∃ W, X.IsSol W := by
  constructor
  · intro h X hX hC
    exact h X.k X.r X.z X.c X.u X.v X.b hX.1 hC X.H X.σ hX.2.1 X.Vp X.π hX.2.2.1 X.w hX.2.2.2.1 X.μG X.μS X.ν
      hX.2.2.2.2.1 hX.2.2.2.2.2.1 hX.2.2.2.2.2.2
  · intro h k r z c u v b hS hC H _ _ _ σ hσ Vp _ _ _ π hπ w hw μG μS ν hG hS' hQ
    exact h { k := k, r := r, z := z, c := c, u := u, v := v, b := b, H := H, σ := σ, Vp := Vp, π := π, w := w,
              μG := μG, μS := μS, ν := ν } ⟨hS, hσ, hπ, hw, hG, hS', hQ⟩ hC
end Formalism.MainNotions.LeviCoordinates
