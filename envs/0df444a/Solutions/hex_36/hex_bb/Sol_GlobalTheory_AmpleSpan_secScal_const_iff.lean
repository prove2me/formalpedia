-- Prove2me | solution 1 for GlobalTheory.AmpleSpan.secScal_const_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:38:08.714712+00:00
-- url     : https://prove2.me/submissions/cb598dd8-50ca-48d8-8add-e66bb40893d1

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Theorems.hex_f0.hex_c2.Thm_GlobalTheory_AmpleSpan_secScal_iff_sval
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AmpleSpan
open ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.DVR
variable {X X' Y Y' Z : Scheme.{0}}
variable {L : LB X} {K K' : Type} [Fintype K] [Fintype K'] {φ : K → (Y ⟶ X)} {ε : K → ℤ}
  {φ' : K' → (Y' ⟶ X)} {ε' : K' → ℤ} {h : Y' ⟶ Y}
namespace GlobalTheory.AmpleSpan
theorem _root_.solution (hL : L.IsLB) {χ : Y ⟶ X} {χ' : Y' ⟶ X} (e : h ≫ χ = χ')
    {s' : LB.Sec (LB.LinComb L (fun _ : K' => χ') ε')} {s : LB.Sec (LB.LinComb L (fun _ : K => χ) ε)} :
    GeneratorPullback.SecScal L (fun _ => χ') ε' s' (fun _ => χ) ε s h 1 ↔
      ∀ (i : L.ι) (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z), χ' (r z) ∈ L.U i →
        gs (r ≫ h) z _ (s.f fun _ => i) = gs r z _ (s'.f fun _ => i) := by
  subst e
  rw [secScal_iff_sval hL]
  refine ⟨fun H i Z r z hz => ?_, fun H Z r z J hJ => ?_⟩
  · obtain ⟨J, hJ, e⟩ := exists_good L hL z (K := PUnit) (fun _ => r ≫ h ≫ χ) (fun _ => i)
      (fun _ _ _ => rfl) (fun _ => hz)
    have := H Z r z J hJ
    rwa [sval_of s (r ≫ h) z J (fun _ => i) (fun _ => by rw [Category.assoc]; exact e ⟨⟩),
      sval_of s' r z J (fun _ => i) (fun _ => e ⟨⟩)] at this
  · rw [sval_of s (r ≫ h) z J (fun _ => J (r ≫ h ≫ χ)) (fun _ => by rw [Category.assoc])]
    exact H _ Z r z (hJ (r ≫ h ≫ χ))
end GlobalTheory.AmpleSpan
