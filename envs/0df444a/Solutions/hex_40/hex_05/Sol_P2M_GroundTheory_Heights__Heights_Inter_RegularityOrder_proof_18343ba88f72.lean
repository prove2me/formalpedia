-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_RegularityOrder_proof_18343ba88f72
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T05:02:09.451987+00:00
-- url     : https://prove2.me/submissions/6e75afcd-7042-4a1e-9821-0fcb16bf98ee

import Mathlib
import Definitions.hex_d8.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsTerLast
import Definitions.hex_97.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsTerTer
import Definitions.hex_58.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsTerFurther
import Definitions.hex_b1.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_OrderOfIntegral
import Theorems.hex_35.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Inter_RegularityOrder_order_of_integral_a91448df245e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField
noncomputable section
namespace GroundTheory.Heights₂.Heights.Inter
namespace RegularityOrder
theorem _root_.solution (h₁ : RegularityFunctionFieldNumber.Statement) (h₂ : RegularityDenominator.Statement)
    (h₃ : RegularityIntegral.Statement) : RegularityOrder.Statement := by
  intro K _ ι _ P hP
  let f : funField P →ₐ[ℤ] FractionRing (MRing ι ⧸ P) :=
    { (funField P).subtype with commutes' := fun r => by simp }
  have hint₀ : ∀ x ∈ regRing P, IsIntegral ℤ x := fun x hx =>
    (isIntegral_algHom_iff f Subtype.val_injective).1 (h₃ K ι P hP ⟨x, hx⟩)
  obtain ⟨hF, hN⟩ := h₁ K ι P hP
  let _ : Field (funField P) := hF.toField
  have := hN
  have hint : ∀ x ∈ regRing P, IsIntegral ℤ x := hint₀
  have hden : ∀ x : funField P, ∃ c ∈ regRing P, c ≠ 0 ∧ x * c ∈ regRing P := by
    intro x
    obtain ⟨c, hc0, hc⟩ := h₂ K ι P x hP
    exact ⟨c, fun W h1 h2 => (hc W h1 h2).1, hc0, fun W h1 h2 => (hc W h1 h2).2⟩
  obtain ⟨hfin, hfree, hrank⟩ := RegularityOrder.order_of_integral (F := funField P) (regRing P) hint hden
  exact ⟨hfree, hfin, fun _ _ => hrank⟩
end RegularityOrder
end GroundTheory.Heights₂.Heights.Inter
