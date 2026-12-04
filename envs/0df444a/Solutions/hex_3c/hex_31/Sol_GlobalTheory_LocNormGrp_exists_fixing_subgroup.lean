-- Prove2me | solution 1 for GlobalTheory.LocNormGrp.exists_fixing_subgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:49:59.816575+00:00
-- url     : https://prove2.me/submissions/4b681996-b295-456a-a77a-df58ed3ff40d

import Mathlib
import Definitions.hex_d0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasNormGroups
import Definitions.hex_71.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChevalleyUnits_44a913e24a17d21a
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_31.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecompositionGroupLocalGaloisIso
import Definitions.hex_2f.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalEmbeddingOverPlace
import Definitions.hex_e4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalEmbeddingsTowerCompatibleStatement
import Definitions.hex_ca.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLocalExtensionOfFiniteIndexWeilSubgroupStatement
import Definitions.hex_f7.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlobalArtinLocalIdeleInjectiveStatement
import Definitions.hex_ce.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilGroupRestriction
import Definitions.hex_42.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocUnitApply
import Definitions.hex_14.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsoluteGaloisAbelianizationEqOneOfMemOpenSubgro
import Definitions.hex_5c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenIdeleSubgroupContainsCongruenceUnits
import Definitions.hex_8f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormCloseToOneOfCloseAbovePlace
import Definitions.hex_15.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetPlacesOverFinsetPlaces
import Definitions.hex_68.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdLocalValuesGlobalOverPlacesAboveStatement
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_38.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAbelianizedGaloisHomOfClosureIso
import Definitions.hex_b5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTotallyPositiveApproxAtFinitePlaces
import Definitions.hex_2c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdIdeleCharacterEqOneOfTotallyPositive
import Definitions.hex_d2.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormTotallyPositiveOfTotallyPositiveNeZero
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ArtinTransportAlgClosureEquivStatement
import Definitions.hex_eb.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitsAdicCompletionHomExtOfIsOpenKer
import Definitions.hex_2a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsWeilOfFixesStatement
import Definitions.hex_13.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalEmbeddingWeilActionFiniteExtensionStatement
import Definitions.hex_a1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletionEmbeddingCompatibleClosuresStatement
import Definitions.hex_28.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalArtinHasNormGroups
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_0e.hex_2b.Thm_GlobalTheory_LocDec_decomposition_mulEquiv_galLoc
import Theorems.hex_07.hex_20.Thm_GlobalTheory_LocDict_Lifts_eq
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_08.hex_e4.Thm_GlobalTheory_SmGL_IsProductIso_comm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_f8.hex_f2.Thm_GlobalTheory_WeilDeligne_Weil_le_Dec
import Theorems.hex_15.hex_9b.Thm_ReciprocityTheory_Gal_Ine_le_Dec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix MeasureTheory TensorProduct Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocDict
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.LocNormGrp
namespace GlobalTheory.LocNormGrp
theorem _root_.solution : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (ι : Ω →ₐ[E] Kbar w), IsLocEmb A w ι → ∀ L : IntermediateField (w.adicCompletion E) (Kbar w), Neutral.B1.IsFiniteAbelian (w.adicCompletion E) L → ∃ H : Subgroup (Weil h), H.FiniteIndex ∧ IsOpen {σ : Ine (F := E) A | ineIncl h σ ∈ H} ∧ (∀ (σ : Weil h) (g : GalLoc w), Lifts ι g σ → (σ ∈ H ↔ ∀ z ∈ L, g z = z)) ∧ ∀ a : Weil h →* (w.adicCompletion E)ˣ, IsLocalArtin h a → a.ker ≤ H := by
  intro E Ω _ _ _ _ _ A w h ι hι L hL
  obtain ⟨θ, hθ, -, hl⟩ := GlobalTheory.LocDec.decomposition_mulEquiv_galLoc E Ω A w h ι hι
  haveI := hL.finiteDimensional
  haveI := hL.isGalois
  let ψ : Weil h →* GalLoc w := θ.toMonoidHom.comp (Subgroup.inclusion (Weil_le_Dec h))
  let r : Weil h →* (L ≃ₐ[w.adicCompletion E] L) := (AlgEquiv.restrictNormalHom L).comp ψ
  have hr : ∀ σ, σ ∈ r.ker ↔ ψ σ ∈ L.fixingSubgroup := fun σ => by
    rw [← IntermediateField.restrictNormalHom_ker]; rfl
  have hop : IsOpen {σ : Ine (F := E) A | ineIncl h σ ∈ r.ker} := by
    have e : {σ : Ine (F := E) A | ineIncl h σ ∈ r.ker} =
        (fun σ : Ine (F := E) A => θ (Subgroup.inclusion (Ine_le_Dec A) σ)) ⁻¹' (L.fixingSubgroup : Set (GalLoc w)) :=
      Set.ext fun σ => hr _
    rw [e]
    exact L.fixingSubgroup_isOpen.preimage (hθ.comp (continuous_subtype_val.subtype_mk _))
  refine ⟨r.ker, inferInstance, hop, fun σ g hg => ?_, fun a ha σ hσ => ?_⟩
  · have e : θ.symm g = Subgroup.inclusion (Weil_le_Dec h) σ := by
      have := hl (θ.symm g)
      rw [θ.apply_symm_apply] at this
      exact Subtype.ext (this.eq hg)
    have e2 : ψ σ = g := by
      show θ _ = g
      rw [← e, θ.apply_symm_apply]
    rw [hr, e2, IntermediateField.mem_fixingSubgroup_iff]
  · letI : CommGroup (L ≃ₐ[w.adicCompletion E] L) :=
      { (inferInstance : Group (L ≃ₐ[w.adicCompletion E] L)) with mul_comm := hL.comm }
    by_contra hne
    obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (L ≃ₐ[w.adicCompletion E] L) ℂ
      (a := r σ) hne
    have hs : WeilDeligne.IsSmooth (χ.comp r) := by
      refine Subgroup.isOpen_mono (H₁ := r.ker.comap (ineIncl h)) (H₂ := (χ.comp r).ker.comap (ineIncl h))
        (Subgroup.comap_mono fun s hs => ?_) hop
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.1 hs, map_one]
    obtain ⟨χ', -, e⟩ := ha.factor _ hs
    apply hχ
    have : χ (r σ) = χ' (a σ) := DFunLike.congr_fun e σ
    rw [MonoidHom.mem_ker.1 hσ, map_one] at this
    exact this
end GlobalTheory.LocNormGrp
