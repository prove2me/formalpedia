-- Prove2me | solution 1 for GlobalTheory.PresCharts.exists_of_mem_chartOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:57:09.459151+00:00
-- url     : https://prove2.me/submissions/60e03db5-81ee-4b00-9f47-4315f222c0b3

import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Definitions.hex_71.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartsSquareZeroPresentedScheme
import Theorems.hex_ad.hex_1b.Thm_GlobalTheory_PresCharts_range_affPt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs GlobalTheory.LBObs GlobalTheory.AbLaw GlobalTheory.AbDual GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PresCharts
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {π : R →+* R₀} {X₀ : Scheme.{0}}
  {s₀ : X₀ ⟶ Sp R₀} {S : Sys I π s₀} {X : Scheme.{0}} {s : X ⟶ Sp R} {i : X₀ ⟶ X}
namespace GlobalTheory.PresCharts
theorem _root_.solution (hI : I ^ 2 = 0) (P : S.Presents s i) (T : AffOp X₀) (x : X)
    (hx : x ∈ chartOpen P T) : ∃ x₀ ∈ T.unop.1, i x₀ = x := by
  haveI := P.isOpen T
  change x ∈ ((P.y T).opensRange : Set X) at hx
  rw [Scheme.Hom.coe_opensRange] at hx
  obtain ⟨q, rfl⟩ := hx
  obtain ⟨q₀, rfl⟩ := (S.surjective_spMap_p hI T).surj q
  refine ⟨affPt s₀ T.unop q₀, ?_, ?_⟩
  · have : affPt s₀ T.unop q₀ ∈ Set.range (affPt s₀ T.unop) := Set.mem_range_self _
    rw [range_affPt] at this
    exact this
  · rw [← Scheme.Hom.comp_apply, ← P.red T, Scheme.Hom.comp_apply]
end GlobalTheory.PresCharts
