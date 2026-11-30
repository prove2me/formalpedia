-- Prove2me | solution 1 for GlobalTheory.AdicColimit.isAdicColimit_of_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:30:21.88783+00:00
-- url     : https://prove2.me/submissions/20ab8699-3326-4ce6-804f-31eb091eb475

import Mathlib
import Definitions.hex_26.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegUnif
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_77.hex_11.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicColimitOfFactor
import Theorems.hex_30.hex_c3.Thm_P2M_GlobalTheory_AdicColimit_thickMap___b1d818a36ff7
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [reassoc] GlobalTheory.AdicColimit.thickMap_ι

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AdicColimit
variable {R : Type} [CommRing R] (I : Ideal R)
variable {I}
namespace GlobalTheory.AdicColimit
theorem _root_.solution {T : Over (Spec (CommRingCat.of R))} (n : ℕ)
    (σ : T.left ⟶ Spec (CommRingCat.of (R ⧸ I ^ (n + 1)))) (hσ : σ ≫ thick R I n = T.hom) : IsAdicColimit I T := by
  intro X f hf
  let s : T.left ⟶ (thickObj R I n T).left := pullback.lift (𝟙 _) σ ((Category.id_comp _).trans hσ.symm)
  have hs : s ≫ thickι I n T = 𝟙 _ := pullback.lift_fst _ _ _
  have key : ∀ (m k : ℕ) (W : Scheme.{0}) (a : W ⟶ (thickObj R I m T).left) (b : W ⟶ (thickObj R I (m + k) T).left),
      a ≫ thickι I m T = b ≫ thickι I (m + k) T → a ≫ f m = b ≫ f (m + k) := by
    intro m k
    induction k generalizing m with
    | zero => intro W a b h; rw [(cancel_mono _).1 h]; rfl
    | succ k ih =>
      intro W a b h
      have := ih (m + 1) W (a ≫ thickMap R I m T)
      rw [show m + 1 + k = m + (k + 1) by omega] at this
      rw [← this b (by rw [Category.assoc, thickMap_ι, h]), Category.assoc, hf]
  refine ⟨s ≫ f n, fun e => ?_, fun g hg => by rw [← hg n, reassoc_of% hs]⟩
  rw [← Category.assoc]
  rcases le_total e n with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [← key e k _ (𝟙 _) _ (by rw [Category.assoc, hs, Category.id_comp, Category.comp_id]), Category.id_comp]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [key n k _ _ (𝟙 _) (by rw [Category.assoc, hs, Category.id_comp, Category.comp_id]), Category.id_comp]
end GlobalTheory.AdicColimit
