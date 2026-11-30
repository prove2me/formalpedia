-- Prove2me | solution 1 for GlobalTheory.GtDescent.exists_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:46:42.261106+00:00
-- url     : https://prove2.me/submissions/345db4d3-68e3-4bf9-89c9-1aa7c7c322af

import Mathlib
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_c1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsAdicCompleteOfNe
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_31.hex_60.Thm_GlobalTheory_FormalPoint_IsPointOf_mul
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f9.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_top_le_iff_cpt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GtDescent
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.GtDescent
theorem _root_.solution {V O : Type} [CommRing V] [CommRing O] [IsLocalRing O] {X : Scheme.{0}} (q : X ⟶ Sp V)
    [LocallyOfFiniteType q] (j : V →+* O) (y : Sp O ⟶ X) (hy : y ≫ q = spMap j) :
    ∃ s : Finset O, ∀ (W : Type) [CommRing W] (f : V →+* W) (κ : W →+* O), Function.Injective κ → κ.comp f = j →
      (∀ x ∈ s, x ∈ κ.range) → ∃ y' : Sp W ⟶ X, y' ≫ q = spMap f ∧ spMap κ ≫ y' = y := by
  classical
  obtain ⟨U, hU, hz, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := y (cpt O)) trivial
  have hr : Set.range y ⊆ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]
    rintro _ ⟨x, rfl⟩
    exact (top_le_iff_cpt y U).2 hz (Set.mem_univ x)
  obtain ⟨φ, hφ⟩ : ∃ φ : Γ(X, U) ⟶ CommRingCat.of O, Spec.map φ ≫ hU.fromSpec = y :=
    ⟨Spec.preimage (IsOpenImmersion.lift hU.fromSpec y hr), by rw [Spec.map_preimage, IsOpenImmersion.lift_fac]⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : CommRingCat.of V ⟶ Γ(X, U), Spec.map ρ = hU.fromSpec ≫ q := ⟨_, Spec.map_preimage _⟩
  have hft : ρ.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hρ]
    infer_instance
  have hj : ρ ≫ φ = CommRingCat.ofHom j := Spec.map_injective (by
    rw [Spec.map_comp, hρ, ← Category.assoc, hφ, hy])
  letI := ρ.hom.toAlgebra
  obtain ⟨s, hs⟩ := (hft : Algebra.FiniteType V Γ(X, U)).out
  refine ⟨s.image φ.hom, fun W _ f κ hκ hf hs' => ?_⟩
  have hmem : ∀ a, φ.hom a ∈ κ.range := by
    intro a
    have ha : a ∈ Algebra.adjoin V (s : Set Γ(X, U)) := hs ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact hs' _ (Finset.mem_image_of_mem _ hx)
    | algebraMap r => exact ⟨f r, (DFunLike.congr_fun hf r).trans (congrArg (fun q => q.hom r) hj).symm⟩
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  let e : W ≃+* κ.range := RingEquiv.ofBijective κ.rangeRestrict
    ⟨fun a b h => hκ (congrArg Subtype.val h), κ.rangeRestrict_surjective⟩
  let ψ : Γ(X, U) →+* W := e.symm.toRingHom.comp (φ.hom.codRestrict κ.range hmem)
  have hψ : ∀ a, κ (ψ a) = φ.hom a := fun a => congrArg Subtype.val (e.apply_symm_apply ⟨_, hmem a⟩)
  refine ⟨Spec.map (CommRingCat.ofHom ψ) ≫ hU.fromSpec, ?_, ?_⟩
  · rw [Category.assoc, ← hρ, ← Spec.map_comp]
    congr 1
    ext r
    exact hκ ((hψ _).trans ((congrArg (fun q => q.hom r) hj).trans (DFunLike.congr_fun hf r).symm))
  · rw [← hφ, ← Category.assoc]
    congr 1
    refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
    ext a
    exact hψ a
end GlobalTheory.GtDescent
