-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.clean_symbol_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:56:48.266165+00:00
-- url     : https://prove2.me/submissions/64a4a957-3184-44db-91e4-dd3985243892

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_db.hex_ba.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWPow_antitone
import Theorems.hex_03.hex_51.Thm_Formalism_CountingSumsFrames_Top_cleanInduction
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h1 : SymbolOrderGeLevel D) (h2 : RawSymbolOrderRemaining D) (h3 : OrderClaimRemaining D)
    (p n' r k : ℕ) [Fact p.Prime] [NeZero n'] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra (WF p n') O] (S : UniformizedDVR p O) (hO : OHyp p n' O S) (hH : CommonHypotheses p n' r k)
    (Fr : Frames n' r) (L₁ N₁ : ℕ) (hV : Fr.Valid L₁ N₁) (Q : ℕ) (hQ : TwistBound p Fr Q)
    (g : Matrix (Fin k) (Fin k) (WF p n')) (hg : IsGLW g)
    (c' o : ℕ) (n : ℕ) (τ : Fin n → Term n' k O)
    (hτ : ∀ i, (τ i).Valid p n' S.w n' r Q g ∧ (τ i).InTops Fr ∧ o ≤ (τ i).level) :
    ∃ F : MvPolynomial (TV n' k) (KK O), InA F ∧ OnTops Fr F ∧
      InWj S.w (subst p n' O S.w n' r g F - ∑ i, (τ i).sym p n' S.w Fr hH.2.2.1 g c' ((2 * Q + 3) * c') c')
        (o + c') ∧
      ∀ g' : Matrix (Fin k) (Fin k) (WF p n'), IsGLW g' → ratPlane p n' r g' ≠ ratPlane p n' r g →
        ordGe p n' O S.w n' r g' F (o + c') := by
  let T := {x : ℕ × Term n' k O × ℕ × ℕ // x.2.1.Valid p n' S.w n' r Q g ∧ x.2.1.InTops Fr}
  let sb := (subst p n' O S.w n' r g).toRingHom.toAddMonoidHom
  have key := Formalism.CountingSumsFrames.Top.cleanInduction (MvPolynomial (TV n' k) (KK O)) ⊤ (fun j => wPowerSubgroup S.w j)
    (fun j => (highOrderTopsSubgroup p n' S.w Fr g j).map sb)
    (fun i j hij P hP => inWPow_antitone hij hP)
    (fun i j hij P hP => by
      obtain ⟨F, ⟨hF1, hF2, hF3⟩, rfl⟩ := hP
      exact ⟨F, ⟨hF1, hF2, fun g' a b => inWPow_antitone hij (hF3 g' a b)⟩, rfl⟩)
    T (fun x => x.1.2.1.level) (fun x => ((x.1.2.2.1 : ℤ), (x.1.2.2.2 : ℤ)))
    (fun x => x.1.2.1.sym p n' S.w Fr hH.2.2.1 g c' x.1.2.2.1 x.1.2.2.2)
    (fun x => subst p n' O S.w n' r g (x.1.2.1.raw p n' S.w Fr hH.2.2.1 g c' x.1.2.2.1 x.1.2.2.2))
    o c' Q
    (fun x => ⟨AddSubgroup.mem_top _, AddSubgroup.mem_top _⟩)
    (fun x => h1 p n' r k O S hO hH Fr L₁ N₁ hV Q hQ g hg c' _ _ x.1.2.1 x.2.1 x.2.2)
    (fun x => ⟨_, h2 p n' r k O S hO hH Fr L₁ N₁ hV Q hQ g hg c' _ _ x.1.2.1 x.2.1 x.2.2, rfl⟩)
    (by
      intro x hx hmu hla
      obtain ⟨m, τ', mu', la', ρ, hρ, heq, hch⟩ :=
        h3 p n' r k O S hO hH Fr L₁ N₁ hV Q hQ g hg c' o _ _ x.1.2.1 x.2.1 x.2.2 hx hmu hla
      let e : Fin m → T := fun i => ⟨(i.val, τ' i, mu' i, la' i), (hch i).1, (hch i).2.1⟩
      have he : Function.Injective e := by
        intro i j hij
        have := congrArg (fun y : T => y.1.1) hij
        exact Fin.ext this
      refine ⟨Finset.univ.image e, ρ, hρ, AddSubgroup.mem_top _, ?_, ?_⟩
      · rw [Finset.sum_image (fun i _ j _ h => he h)]
        exact heq
      · intro y hy
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hy
        exact ⟨(hch i).2.2.1, (hch i).2.2.2.1, Prod.ext (hch i).2.2.2.2.1 (hch i).2.2.2.2.2⟩)
  let e : Fin n → T := fun i => ⟨(i.val, τ i, (2 * Q + 3) * c', c'), (hτ i).1, (hτ i).2.1⟩
  have he : Function.Injective e := by
    intro i j hij
    have := congrArg (fun y : T => y.1.1) hij
    exact Fin.ext this
  obtain ⟨f, -, hf1, F, ⟨hF1, hF2, hF3⟩, rfl⟩ := key (Finset.univ.image e) (by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨(hτ i).2.2, rfl⟩)
  rw [Finset.sum_image (fun i _ j _ h => he h)] at hf1
  exact ⟨F, hF1, hF2, hf1, hF3⟩
end Formalism.MainNotions.G.WittFrameLocaliserOrders
