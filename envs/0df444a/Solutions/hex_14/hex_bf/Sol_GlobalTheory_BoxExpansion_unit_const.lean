-- Prove2me | solution 1 for GlobalTheory.BoxExpansion.unit_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:20:10.398427+00:00
-- url     : https://prove2.me/submissions/d1db1fa7-03bf-42aa-be6c-70acaa234aa1

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.BoxExpansion
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FieldBaseChange
namespace GlobalTheory.BoxExpansion
theorem _root_.solution (hG : GlobalFnsSt) {K : Type} [Field K] (A : PolAV (Spec (CommRingCat.of K)))
    {Y : Over (Spec (CommRingCat.of K))} (g : Y ≅ A.A) (u : Γ(Y.left, ⊤)ˣ) :
    ∃ c : K, c ≠ 0 ∧ u.val = scal Y.hom c := by
  have hb : Function.Bijective (scal Y.hom : K → Γ(Y.left, ⊤)) := by
    have h₁ := hG _ A.A A.isAb
    have : IsIso g.hom.left := inferInstanceAs (IsIso ((Over.forget _).map g.hom))
    have h₂ : Function.Bijective g.hom.left.appTop.hom := ConcreteCategory.bijective_of_isIso (g.hom.left.app ⊤)
    have h₃ : Function.Bijective (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom :=
      ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of K)).inv
    rw [← Over.w g.hom]
    exact h₂.comp (h₁.comp h₃)
  obtain ⟨c, hc⟩ := hb.2 u.val
  refine ⟨c, fun h => ?_, hc.symm⟩
  have h₀ : scal Y.hom (0 : K) = 0 := by simp [scal]
  have h₁ : scal Y.hom (1 : K) = 1 := by simp [scal]
  rw [h, h₀] at hc
  exact zero_ne_one (hb.1 (h₀.trans (Eq.trans (by rw [← u.mul_inv, ← hc, zero_mul]) h₁.symm)))
end GlobalTheory.BoxExpansion
