-- Prove2me | solution 1 for GlobalTheory.BasicOpenLocalExtension.exists_glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:01:39.725119+00:00
-- url     : https://prove2.me/submissions/31bb894e-4156-4a4d-99da-b542af275edf

import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_b0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemBasicOpenOfMemClosure
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open GlobalTheory GlobalTheory.BasicOpenLocalExtension
namespace GlobalTheory.BasicOpenLocalExtension
theorem _root_.solution {T X Y : Scheme.{0}} [IsReduced Y] [X.IsSeparated] (j : T ⟶ Y) [IsDominant j]
    (g : T ⟶ X) {ι : Type} (V : ι → Y.Opens) (hV : IsOpenCover V) (h : ∀ i, (V i).toScheme ⟶ X)
    (hh : ∀ i, j ∣_ V i ≫ h i = (j ⁻¹ᵁ V i).ι ≫ g) : ∃ π : Y ⟶ X, j ≫ π = g := by
  have key : ∀ i {Q : Scheme.{0}} (a : Q ⟶ T) (b : Q ⟶ (V i).toScheme),
      a ≫ j = b ≫ (V i).ι → b ≫ h i = a ≫ g := by
    intro i Q a b hab
    have H := isPullback_morphismRestrict j (V i)
    have e₁ := H.lift_fst b a hab.symm
    have e₂ := H.lift_snd b a hab.symm
    rw [← e₁, Category.assoc, hh, ← Category.assoc, e₂]
  have compat : ∀ x y : ι, pullback.fst (V x).ι (V y).ι ≫ h x = pullback.snd (V x).ι (V y).ι ≫ h y := by
    intro x y
    let w : pullback (V x).ι (V y).ι ⟶ Y := pullback.fst _ _ ≫ (V x).ι
    have : IsOpenImmersion w := inferInstance
    have : IsReduced (pullback (V x).ι (V y).ι) := isReduced_of_isOpenImmersion w
    have : IsDominant (pullback.snd j w) :=
      IsZariskiLocalAtTarget.of_isPullback (P := @IsDominant) (IsPullback.of_hasPullback j w)
        inferInstance
    refine ext_of_isDominant (pullback.snd j w) ?_
    rw [← Category.assoc, ← Category.assoc, key x (pullback.fst j w), key y (pullback.fst j w)]
    · rw [pullback.condition, Category.assoc]
      exact congrArg _ pullback.condition
    · rw [pullback.condition, Category.assoc]
  let 𝒰 := Y.openCoverOfIsOpenCover V hV
  let π : Y ⟶ X := 𝒰.glueMorphisms h compat
  have hπ : ∀ i : ι, (V i).ι ≫ π = h i := fun i ↦ 𝒰.ι_glueMorphisms h compat i
  refine ⟨π, Scheme.Cover.hom_ext (𝒰.pullback₁ j) _ _ fun i : ι ↦ ?_⟩
  change pullback.fst j (V i).ι ≫ _ = pullback.fst j (V i).ι ≫ _
  rw [pullback.condition_assoc, hπ]
  exact key i _ _ pullback.condition
end GlobalTheory.BasicOpenLocalExtension
