-- Prove2me | solution 1 for GlobalTheory.AbLaw.finrank_cechLB_homology_extProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:44:45.312878+00:00
-- url     : https://prove2.me/submissions/f2e4331a-dc48-412f-9ea3-6a0db79cd42f

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_7b.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RangeRestrictCompSubtypeOfOrthogonalOfNe
import Definitions.hex_d0.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsAffineOpenBiInfOfLe
import Definitions.hex_01.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSecOnRTensorEquiv
import Definitions.hex_ac.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FinrankCechLBHomologyExtProd
import Theorems.hex_0b.hex_64.Thm_GlobalTheory_AbLaw_isAffineOpen_preimage_inf_of_isSeparated
import Theorems.hex_b3.hex_c2.Thm_GlobalTheory_AbLaw_rs_coord_pullLE_restrict
import Theorems.hex_f9.hex_15.Thm_GlobalTheory_AbLaw_ExtProd_isAffineOpen_inf
import Theorems.hex_42.hex_4c.Thm_GlobalTheory_AbLaw_biInf_sumVertex
import Theorems.hex_d6.hex_16.Thm_GlobalTheory_AbLaw_exists_secOnR_tensor_equiv
import Theorems.hex_39.hex_96.Thm_GlobalTheory_AbLaw_isLB_tw
import Theorems.hex_3b.hex_a5.Thm_GlobalTheory_cech_kuenneth_of_bijective
import Theorems.hex_20.hex_da.Thm_P2M_GlobalTheory_AbLaw_cechLB_homology_equiv_trunc__da0132300080
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.AbLaw
namespace GlobalTheory.AbLaw
theorem _root_.solution : ∀ (K : Type) [Field K] (Y Y' Z : Scheme.{0}) (f : Y ⟶ Spec (CommRingCat.of K)) (f' : Y' ⟶ Spec (CommRingCat.of K)) (p₁ : Z ⟶ Y) (p₂ : Z ⟶ Y') (M : LB Y) (M' : LB Y'), IsPullback p₁ p₂ f f' → M.IsLB → M'.IsLB → IsSeparated f → IsSeparated f' → ∀ (κ₁ : Type) [LinearOrder κ₁] [Fintype κ₁] (U : κ₁ → Y.Opens) (κ₂ : Type) [LinearOrder κ₂] [Fintype κ₂] (W : κ₂ → Y'.Opens) (κ : Type) [LinearOrder κ] [Fintype κ] (D : κ → Z.Opens), (∀ i, IsAffineOpen (U i)) → ⨆ i, U i = ⊤ → (∀ i, IsAffineOpen (W i)) → ⨆ i, W i = ⊤ → (∀ i, IsAffineOpen (D i)) → ⨆ i, D i = ⊤ → (∀ n, Module.Finite K ((cechLB f M U).homology n)) → (∀ n, Module.Finite K ((cechLB f' M' W).homology n)) → ∀ n, Module.finrank K ((cechLB (p₁ ≫ f) (tw (M.pull p₁) (M'.pull p₂) 1) D).homology n) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, Module.finrank K ((cechLB f M U).homology x.1) * Module.finrank K ((cechLB f' M' W).homology x.2) := by
  intro K _ Y Y' Z f f' p₁ p₂ M M' H hM hM' hf hf' κ₁ _ _ U κ₂ _ _ W κ _ _ D hU cU hW cW hD cD hA hB n
  have hY : Y.IsSeparated := ⟨by rw [← terminal.comp_from f]; infer_instance⟩
  have hY' : Y'.IsSeparated := ⟨by rw [← terminal.comp_from f']; infer_instance⟩
  have hp₁ : IsSeparated p₁ := MorphismProperty.of_isPullback H.flip hf'
  obtain ⟨e⟩ := cechLB_homology_equiv_trunc₂ K Z (p₁ ≫ f) (tw (M.pull p₁) (M'.pull p₂) 1) κ D
    κ₁ (fun i => p₁ ⁻¹ᵁ U i) κ₂ (fun j => p₂ ⁻¹ᵁ W j)
    (isLB_tw (LB.isLB_pull hM p₁) (LB.isLB_pull hM' p₂) 1) inferInstance hD cD
    (by rw [← Scheme.Hom.preimage_iSup, cU]; rfl) (by rw [← Scheme.Hom.preimage_iSup, cW]; rfl)
    (fun i V hV => isAffineOpen_preimage_inf_of_isSeparated p₁ (hU i) hV)
    (fun j V hV => isAffineOpen_preimage_inf_of_isSeparated p₂ (hW j) hV)
    (fun i j => ExtProd.isAffineOpen_inf H (hU i) (hW j)) n
  rw [e.finrank_eq]
  let E : κ₁ ⊕ₗ κ₂ → Z.Opens := fun u =>
    Sum.elim (fun i => p₁ ⁻¹ᵁ U i) (fun j => p₂ ⁻¹ᵁ W j) (ofLex u)
  have hO (s : Finset κ₁) (t : Finset κ₂) : ⨅ i ∈ Cube.sumVertex s t, E i =
      p₁ ⁻¹ᵁ (⨅ i ∈ s, U i) ⊓ p₂ ⁻¹ᵁ (⨅ j ∈ t, W j) := by
    rw [biInf_sumVertex, preimage_biInf, preimage_biInf]
    rfl
  have hs (s : Finset κ₁) (h : s.Nonempty) : IsAffineOpen (⨅ i ∈ s, U i) :=
    IsAffineOpen.biInf (s : Set κ₁) s.finite_toSet h fun i _ => hU i
  have ht (t : Finset κ₂) (h : t.Nonempty) : IsAffineOpen (⨅ j ∈ t, W j) :=
    IsAffineOpen.biInf (t : Set κ₂) t.finite_toSet h fun j _ => hW j
  choose m hm using fun (s : Finset κ₁) (t : Finset κ₂) (h : s.Nonempty) (h' : t.Nonempty) =>
    exists_secOnR_tensor_equiv K Y Y' Z f f' p₁ p₂ M M' H hM hM' _ _ _
      ((hO s t).le.trans inf_le_left) ((hO s t).le.trans inf_le_right) (hs s h) (ht t h') (hO s t)
  refine (cech_kuenneth_of_bijective (secCube f M U) (secCube f' M' W)
    (secCube (p₁ ≫ f) (tw (M.pull p₁) (M'.pull p₂) 1) E)
    (fun s t h h' => (m s t h h').toLinearMap) (fun s t h h' => (m s t h h').bijective)
    (fun {s s' t t'} h₁ h₂ h h' a b => SecOn.tw_ext fun p l => ?_) hA hB n).2
  have hE := iInf_le_iInf_of_subset E (Cube.sumVertex_mono h h')
  refine (hm s' t' (h₁.mono h) (h₂.mono h') (SecOn.restrict M (iInf_le_iInf_of_subset U h) a)
    (SecOn.restrict M' (iInf_le_iInf_of_subset W h') b) p l).trans
    (Eq.trans ?_ (congrArg (rs Z (inf_le_inf_right _ hE)) (hm s t h₁ h₂ a b p l)).symm)
  rw [map_mul]
  exact congrArg₂ (· * ·) (rs_coord_pullLE_restrict p₁ _ hE _ _ a p _ _ _)
    (rs_coord_pullLE_restrict p₂ _ hE _ _ b l _ _ _)
end GlobalTheory.AbLaw
