-- Prove2me | solution 1 for GlobalTheory.SectionRatio.ratio_glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:48:15.542214+00:00
-- url     : https://prove2.me/submissions/9587bb9f-d254-4825-be6c-0c5f87a33fa3

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_44.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MemBasicOpenIffGs
import Theorems.hex_2a.hex_d9.Thm_GlobalTheory_SectionRatio_exists_ratio
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_6f.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_pullMulSec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.SectionRatio
open ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
namespace GlobalTheory.SectionRatio
theorem _root_.solution : ∀ (X Y : Scheme.{0}) (L : LB X), L.IsLB → ∀ (K₁ K₂ K₃ : Type) [Fintype K₁] [Fintype K₂] [Fintype K₃] (φ₁ : K₁ → (Y ⟶ X)) (ε₁ : K₁ → ℤ) (φ₂ : K₂ → (Y ⟶ X)) (ε₂ : K₂ → ℤ) (φ₃ : K₃ → (Y ⟶ X)) (ε₃ : K₃ → ℤ) (h : Y ⟶ Y), Geo.Tor.FormEq φ₁ ε₁ (Sum.elim (fun k => h ≫ φ₂ k) φ₃) (Sum.elim ε₂ ε₃) → ∀ (u : LB.Gen (LB.LinComb L φ₃ ε₃)), u.IsGen → ∀ (Ix : Type) (s'' : Ix → LB.Sec (LB.LinComb L φ₁ ε₁)) (s : Ix → LB.Sec (LB.LinComb L φ₂ ε₂)), (∀ (y : Y) (J), Geo.Tor.Good L y J → ∃ i, IsUnit (Geo.Tor.sval (s i) h y J)) → (∀ i i' (y : Y) (J), Geo.Tor.Good L y J → Geo.Tor.sval (s'' i) (𝟙 Y) y J * Geo.Tor.sval (s i') h y J = Geo.Tor.sval (s'' i') (𝟙 Y) y J * Geo.Tor.sval (s i) h y J) → ∃ c : Γ(Y, ⊤), ∀ i (y : Y) (J), Geo.Tor.Good L y J → Geo.Tor.sval (s'' i) (𝟙 Y) y J = Geo.Tor.gs (𝟙 Y) y ⊤ c * (Geo.Tor.sval (s i) h y J * (Geo.Tor.val u (𝟙 Y) y J).val) := by
  intro X Y L hL K₁ K₂ K₃ _ _ _ φ₁ ε₁ φ₂ ε₂ φ₃ ε₃ h hF u hu Ix s'' s hs hx
  have hF' : Geo.Tor.FormEq (Sum.elim (fun k => h ≫ φ₂ k) φ₃) (Sum.elim ε₂ ε₃) φ₁ ε₁ :=
    fun U _ g => (hF U g).symm
  choose b hb using fun i => Geo.Tor.exists_sec hL hF' (Geo.Tor.pullMulSec (s i) h u hu)
  have key : ∀ i (y : Y) (J), Geo.Tor.Good L y J →
      Geo.Tor.sval (b i) (𝟙 Y) y J = Geo.Tor.sval (s i) h y J * (Geo.Tor.val u (𝟙 Y) y J).val := by
    intro i y J hJ
    rw [hb i Y (𝟙 Y) y J hJ, Geo.Tor.sval_pullMulSec (s i) h u hu (𝟙 Y) y hJ, Category.id_comp]
  obtain ⟨c, hc⟩ := _root_.GlobalTheory.SectionRatio.exists_ratio hL s'' b
    (fun y J hJ => by
      obtain ⟨i, hi⟩ := hs y J hJ
      exact ⟨i, by rw [key i y J hJ]; exact hi.mul (Geo.Tor.val u (𝟙 Y) y J).isUnit⟩)
    (fun i i' y J hJ => by
      rw [key i y J hJ, key i' y J hJ]
      linear_combination (Geo.Tor.val u (𝟙 Y) y J).val * hx i i' y J hJ)
  refine ⟨c, fun i y J hJ => ?_⟩
  rw [hc i y J hJ, key i y J hJ]
end GlobalTheory.SectionRatio
