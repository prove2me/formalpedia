-- Prove2me | solution 1 for Formalism.MainNotions.G.TwTie.twU_of_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:03:19.153494+00:00
-- url     : https://prove2.me/submissions/ce0ea5fa-3640-418f-a459-38cdea62624d

import Definitions.hex_e1.hex_0d.Def_Formalism_SharpRestriction_SmoothDesignExistence_SumOverPrimesHypotheses
import Definitions.hex_15.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_LatticeMultiplicityLemmas_LatticeMultiplicityCheck_Retype

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TwTie
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
namespace Formalism.MainNotions.G.TwTie
theorem _root_.solution (𝒞 : FamClass) (hV : LatticeMultiplicityComparison) (h : TwistedUnitaryFamilyClosed 𝒞) :
    Closed 𝒞 fun Fm _ => ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (hx : Fm.x1 < x) (i : Fm.Ix x),
      ∃ LC, WeilJacquetShalikaLaw.CmpV (Fm.ex x hx i).cmp (Fm.X x i) (Fm.ex x hx i).tw (Pk.reW (Fm.Gy x i) LC) ∧ Pk.SysTw (Fm.D x i) (Fm.L x i)
        (Fm.Gx x i) Fm.GK (Fm.X x i) (Pk.reW (Fm.Gy x i) LC) (Fm.ex x hx i).lev (Fm.ex x hx i).errX Fm.cX.err 1 := by
  obtain ⟨a, ha, hP⟩ := h
  refine ⟨a, ha, fun e he hle => ?_⟩
  obtain ⟨K, hK⟩ := hP e he hle
  refine ⟨K, fun Fm CH hcl hL => ?_⟩
  obtain ⟨x0, h0⟩ := hK Fm CH hcl hL
  refine ⟨x0, fun x hx hx1 i => ?_⟩
  obtain ⟨T, hT⟩ := h0 x hx hx1 i
  exact ⟨T.LC, hV _ T, hT⟩
end Formalism.MainNotions.G.TwTie
