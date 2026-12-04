-- Prove2me | solution 1 for GlobalTheory.QkNumberField.exists_finite_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:56:22.140947+00:00
-- url     : https://prove2.me/submissions/4c3ac68b-1f87-4a46-9ff9-5ce0500804fb

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_6d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsPullQk
import Definitions.hex_1c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtExtOfTorsion
import Definitions.hex_a3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiEvenTauBimultDescendOfInjective
import Definitions.hex_7b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullDegCancelTowerOfFields
import Definitions.hex_a0.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNumberFieldQkPointsComplexDegeneration
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_LiftsToDetOne_mul
import Theorems.hex_b0.hex_d8.Thm_GlobalTheory_LiftsToSymplectic_mul
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9c.hex_f1.Thm_GlobalTheory_TauTwist_IsScalarForm_mul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.QkNumberField
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArcPull GlobalTheory.TorusExt GlobalTheory.ArcExt
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
namespace GlobalTheory.QkNumberField
theorem _root_.solution {R K L : Type} [CommRing R] [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (j : R →+* K) {X : Scheme.{0}} (s : X ⟶ Sp R) [LocallyOfFiniteType s] (x : Sp L ⟶ X)
    (hx : x ≫ s = spMap ((algebraMap K L).comp j)) :
    ∃ M : IntermediateField K L, FiniteDimensional K M ∧ ∃ x' : Sp M ⟶ X, spMap M.val.toRingHom ≫ x' = x := by
  obtain ⟨A, u, _, hu, -⟩ := Scheme.exists_affine_mem_range_and_range_subset (X := X)
    (x := x (IsLocalRing.closedPoint L)) (U := ⊤) trivial
  have hr : Set.range x ⊆ Set.range u := by
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim (α := PrimeSpectrum L) y (IsLocalRing.closedPoint L)]
    exact hu
  let ψ : A ⟶ CommRingCat.of L := Spec.preimage (IsOpenImmersion.lift u x hr)
  have hψ : Spec.map ψ ≫ u = x := by rw [Spec.map_preimage, IsOpenImmersion.lift_fac]
  let φ : CommRingCat.of R ⟶ A := Spec.preimage (u ≫ s)
  have hφ : Spec.map φ = u ≫ s := Spec.map_preimage _
  have h₁ : φ.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hφ]; infer_instance
  have hc : φ ≫ ψ = CommRingCat.ofHom ((algebraMap K L).comp j) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hφ, ← Category.assoc, hψ, hx]
  have hc' : ∀ c : R, ψ.hom (φ.hom c) = algebraMap K L (j c) := fun c => congrArg (fun f => f.hom c) hc
  letI := φ.hom.toAlgebra
  obtain ⟨t, ht⟩ : (⊤ : Subalgebra R A).FG := h₁.out
  have : Finite (ψ.hom '' t) := (t.finite_toSet.image _)
  let M := IntermediateField.adjoin K (ψ.hom '' t)
  have hM : ∀ a, ψ.hom a ∈ M := fun a => by
    have ha : a ∈ Algebra.adjoin R (t : Set A) := ht ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact IntermediateField.subset_adjoin _ _ ⟨a, ha, rfl⟩
    | algebraMap r => exact (hc' r) ▸ M.algebraMap_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  refine ⟨M, IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y,
    spMap (ψ.hom.codRestrict M hM) ≫ u, ?_⟩
  rw [← Category.assoc, ← spMap_comp, ← hψ]
  rfl
end GlobalTheory.QkNumberField
