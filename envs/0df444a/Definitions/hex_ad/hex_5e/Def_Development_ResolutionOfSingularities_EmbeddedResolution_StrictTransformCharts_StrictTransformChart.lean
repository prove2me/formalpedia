-- Prove2me | Definitions.hex_ad.hex_5e.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_StrictTransformChart
-- name    : Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_StrictTransformChart
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T17:38:55.140236+00:00
-- url     : https://prove2.me/theorems/ad5e4a98-b9e6-5408-b31f-a6aaa2f61adf
-- title:
--   Strict Transform Chart
-- statement:
--   Definitions and structural lemmas for Strict Transform Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/StrictTransformCharts/StrictTransformChart.lean

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_be.hex_8d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_StrictTransform
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_ec.hex_c3.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChart
import Definitions.hex_13.hex_25.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChartComputations
import Definitions.hex_95.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateDivisorBlowup
import Definitions.hex_8e.hex_7c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateSubstitution
import Definitions.hex_3e.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateBlowupChart
import Definitions.hex_2f.hex_1c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_ChartRing
import Definitions.hex_6a.hex_81.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_CoordinateSubscheme
import Definitions.hex_87.hex_45.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleCoordinates
import Definitions.hex_be.hex_94.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleChartExistence
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Theorems.hex_ea.hex_ef.Thm_AlgebraicGeometry_Scheme_Hom_appLE_congr_hom
import Theorems.hex_d3.hex_80.Thm_Derivation_liftToLocalization_algebraMap
import Theorems.hex_02.hex_df.Thm_Derivation_mapToLocalization_algebraMap
import Theorems.hex_97.hex_b1.Thm_FunctorialResolution_Blowup_IsBlowupAlongIdealSheaf_restrict
import Theorems.hex_e4.hex_c9.Thm_FunctorialResolution_Blowup_reesDegreeZeroEquiv_apply
import Theorems.hex_8a.hex_c1.Thm_FunctorialResolution_EmbeddedResolution_BlowupChart_restrictIdeal_strictTransform_of_mem_of_ne
import Theorems.hex_60.hex_82.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_coordRingHom_X
import Theorems.hex_ca.hex_92.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_coord_def
import Theorems.hex_f4.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_ofCoords_map
import Theorems.hex_18.hex_f6.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_restrictOpens_map
import Theorems.hex_1b.hex_0a.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_restrictToSubscheme_coord
import Theorems.hex_5d.hex_6a.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_basisDerivation_apply
import Theorems.hex_fd.hex_91.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_coord_def
import Theorems.hex_a6.hex_f7.Thm_FunctorialResolution_EmbeddedResolution_coordBlowupSubstMap_appTop_coord
import Theorems.hex_80.hex_8f.Thm_FunctorialResolution_EmbeddedResolution_coordBlowupSubstMap_comp_affineSpaceFinToSpec
import Theorems.hex_af.hex_48.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inl
import Theorems.hex_1a.hex_80.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inr
import Theorems.hex_5b.hex_9a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inl
import Theorems.hex_a3.hex_3a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inr
import Theorems.hex_5f.hex_d0.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_ideal
import Theorems.hex_86.hex_e6.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_zero
import Theorems.hex_65.hex_b1.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheaf_ideal
import Theorems.hex_46.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_pullbackCoord_def
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Derivation.liftToLocalization_algebraMap
attribute [local simp] Derivation.mapToLocalization_algebraMap
attribute [local simp] FunctorialResolution.Blowup.reesDegreeZeroEquiv_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.coordRingHom_X
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.ofCoords_map
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.restrictOpens_map
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.basisDerivation_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordBlowupSubstMap_appTop_coord
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordBlowupSubstMap_comp_affineSpaceFinToSpec
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheaf_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.pullbackCoord_def


set_option autoImplicit false
universe u
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
def complEmbPreimage (m : ℕ) (S : Finset (Fin m)) (a : Fin m) :
    Finset (Fin (m - ({a} : Finset (Fin m)).card)) :=
  Finset.filter (fun i => complOrderEmb m {a} i ∈ S) Finset.univ
theorem mem_complEmbPreimage (m : ℕ) (S : Finset (Fin m)) (a : Fin m)
    (i : Fin (m - ({a} : Finset (Fin m)).card)) :
    i ∈ complEmbPreimage m S a ↔ complOrderEmb m {a} i ∈ S := by
  simp [complEmbPreimage]
variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
  {c : EtaleChart p U m} {S : Finset (Fin m)} {s : Fin m}
theorem blowupChart_restrict_map_comp_coordBlowupSubstMap (B : BlowupChart π c S s) (V : X₁.Opens)
    (hV : V ≤ B.domain) :
    (B.chart.restrict hV).map ≫ coordBlowupSubstMap k m S s =
      π.resLE U V (hV.trans B.domain_le) ≫ c.map := by
  have key : X₁.homOfLE hV ≫ π.resLE U B.domain B.domain_le
      = π.resLE U V (hV.trans B.domain_le) := by
    apply (cancel_mono (Scheme.Opens.ι U)).mp
    rw [Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.homOfLE_ι,
      Scheme.Hom.resLE_comp_ι]
  rw [EtaleChart.restrict_map, Category.assoc, B.comm, ← Category.assoc, key]
def BlowupChart.restrict (B : BlowupChart π c S s) (V : X₁.Opens) (hV : V ≤ B.domain) :
    BlowupChart π c S s where
  domain := V
  domain_le := hV.trans B.domain_le
  chart := B.chart.restrict hV
  comm := blowupChart_restrict_map_comp_coordBlowupSubstMap B V hV
@[simp] theorem BlowupChart.restrict_domain (B : BlowupChart π c S s) (V : X₁.Opens)
    (hV : V ≤ B.domain) : (B.restrict V hV).domain = V := rfl
theorem opensι_appLE_top_eq_topIso_inv {Y : Scheme.{u}} (V : Y.Opens) :
    V.ι.appLE V ⊤ (Scheme.Opens.ι_preimage_self V).ge = V.topIso.inv := by
  simp
  rfl
theorem etaleChart_map_appTop_coord {Y : Scheme.{u}} {K : Type u} [Field K]
    {p' : Y ⟶ Spec (CommRingCat.of K)} {V : Y.Opens} {n : ℕ} (d : EtaleChart p' V n)
    (j : Fin n) :
    (Scheme.Hom.appTop d.map).hom (AffineSpace.coord (Spec (CommRingCat.of K)) (ULift.up j))
      = V.topIso.inv.hom (d.coord j) := by
  rw [EtaleChart.coord_def]
  exact (CommRingCat.inv_hom_apply V.topIso _).symm
theorem appLE_top_top_eq_appTop {A B : Scheme.{u}} (f : A ⟶ B)
    (e : (⊤ : A.Opens) ≤ f ⁻¹ᵁ (⊤ : B.Opens)) :
    f.appLE (⊤ : B.Opens) (⊤ : A.Opens) e = Scheme.Hom.appTop f := by
  have h1 : A.presheaf.map (homOfLE e).op = 𝟙 Γ(A, ⊤) := A.presheaf.map_id (op (⊤ : A.Opens))
  calc f.appLE (⊤ : B.Opens) (⊤ : A.Opens) e
      = f.app (⊤ : B.Opens) ≫ A.presheaf.map (homOfLE e).op := rfl
    _ = f.app (⊤ : B.Opens) ≫ 𝟙 Γ(A, ⊤) := by rw [h1]
    _ = Scheme.Hom.appTop f := Category.comp_id _
theorem strictTransform_preimage_domain_le_preimage (B : BlowupChart π c S s)
    (Z H : X.IdealSheafData)
    (q : (Blowup.strictTransform π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (Blowup.strictTransform π Z H).subschemeι ≫ π) :
    (Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ B.domain ≤ q ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U) := by
  intro y hy
  have h2 : ((Blowup.strictTransform π Z H).subschemeι ≫ π).base y ∈ U := B.domain_le hy
  rw [← hq] at h2
  exact h2
theorem restrictToSubscheme_map_comp_affineSpaceFinToSpec (B : BlowupChart π c S s)
    (hB : IsAffineOpen B.domain) (Z H : X.IdealSheafData)
    [QuasiCompact (strictTransformι π Z H)]
    (hs : s ∈ S) (hZ : restrictIdeal Z U = c.coordIdeal S)
    (a : Fin m) (ha : a ∈ S) (has : a ≠ s) (hH : restrictIdeal H U = c.coordIdeal {a})
    (q : (Blowup.strictTransform π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (Blowup.strictTransform π Z H).subschemeι ≫ π) :
    (B.chart.restrictToSubscheme hB (Blowup.strictTransform π Z H) {a}
        (B.restrictIdeal_strictTransform_of_mem_of_ne Z H hs hZ a ha has hH)).map ≫
          affineSpaceFinToSpec k (m - ({a} : Finset (Fin m)).card) =
      ((Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ B.domain).ι ≫ (q ≫ (H.subschemeι ≫ p)) := by
  have h := (B.chart.restrictToSubscheme hB (Blowup.strictTransform π Z H) {a}
    (B.restrictIdeal_strictTransform_of_mem_of_ne Z H hs hZ a ha has hH)).comp_struct
  rw [h, ← Category.assoc (Blowup.strictTransform π Z H).subschemeι π p, ← hq, Category.assoc]
theorem restrictToSubscheme_map_comp_coordBlowupSubstMap (B : BlowupChart π c S s)
    (hU : IsAffineOpen U) (hB : IsAffineOpen B.domain) (Z H : X.IdealSheafData)
    [QuasiCompact (strictTransformι π Z H)]
    (hs : s ∈ S) (hZ : restrictIdeal Z U = c.coordIdeal S)
    (a : Fin m) (ha : a ∈ S) (has : a ≠ s) (hH : restrictIdeal H U = c.coordIdeal {a})
    (s' : Fin (m - ({a} : Finset (Fin m)).card)) (hs' : complOrderEmb m {a} s' = s)
    (q : (Blowup.strictTransform π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (Blowup.strictTransform π Z H).subschemeι ≫ π) :
    (B.chart.restrictToSubscheme hB (Blowup.strictTransform π Z H) {a}
        (B.restrictIdeal_strictTransform_of_mem_of_ne Z H hs hZ a ha has hH)).map ≫
          coordBlowupSubstMap k (m - ({a} : Finset (Fin m)).card) (complEmbPreimage m S a) s' =
      q.resLE (H.subschemeι ⁻¹ᵁ U) ((Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ B.domain)
          (strictTransform_preimage_domain_le_preimage B Z H q hq) ≫
        (c.restrictToSubscheme hU H {a} hH).map := by
  classical
  have hle := strictTransform_preimage_domain_le_preimage B Z H q hq
  have hr : q.resLE (H.subschemeι ⁻¹ᵁ U)
        ((Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ B.domain) hle ≫ (H.subschemeι ⁻¹ᵁ U).ι
      = ((Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ B.domain).ι ≫ q := by
    rw [Scheme.Hom.resLE_comp_ι]
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, coordBlowupSubstMap_comp_affineSpaceFinToSpec,
      restrictToSubscheme_map_comp_affineSpaceFinToSpec B hB Z H hs hZ a ha has hH q hq,
      (c.restrictToSubscheme hU H {a} hH).comp_struct]
    simp only [← Category.assoc]
    rw [hr]
  · rintro ⟨i₀⟩
    have hL : ∀ j : Fin (m - ({a} : Finset (Fin m)).card),
        (Scheme.Hom.appTop (B.chart.restrictToSubscheme hB (Blowup.strictTransform π Z H) {a}
            (B.restrictIdeal_strictTransform_of_mem_of_ne Z H hs hZ a ha has hH)).map).hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j))
          = ((Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ B.domain).topIso.inv.hom
              (((Blowup.strictTransform π Z H).subschemeι.appLE B.domain
                ((Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ B.domain) le_rfl).hom
                (B.chart.coord (complOrderEmb m {a} j))) := by
      intro j
      rw [etaleChart_map_appTop_coord, EtaleChart.restrictToSubscheme_coord]
    have hM : ∀ j : Fin (m - ({a} : Finset (Fin m)).card),
        (Scheme.Hom.appTop (c.restrictToSubscheme hU H {a} hH).map).hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j))
          = (H.subschemeι ⁻¹ᵁ U).topIso.inv.hom
              ((H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom
                (c.coord (complOrderEmb m {a} j))) := by
      intro j
      rw [etaleChart_map_appTop_coord, EtaleChart.restrictToSubscheme_coord]
    have hkey : H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl
          ≫ q.appLE (H.subschemeι ⁻¹ᵁ U)
              ((Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ B.domain) hle
        = π.appLE U B.domain B.domain_le
          ≫ (Blowup.strictTransform π Z H).subschemeι.appLE B.domain
              ((Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ B.domain) le_rfl := by
      rw [Scheme.Hom.appLE_comp_appLE q H.subschemeι U (H.subschemeι ⁻¹ᵁ U)
          ((Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ B.domain) le_rfl hle,
        Scheme.Hom.appLE_comp_appLE (Blowup.strictTransform π Z H).subschemeι π U B.domain
          ((Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ B.domain) B.domain_le le_rfl]
      exact Scheme.Hom.appLE_congr_hom hq _ _ _ _
    have hkeyfun : ∀ x : Γ(X, U),
        (q.appLE (H.subschemeι ⁻¹ᵁ U)
            ((Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ B.domain) hle).hom
          ((H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom x)
        = ((Blowup.strictTransform π Z H).subschemeι.appLE B.domain
            ((Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ B.domain) le_rfl).hom
          ((π.appLE U B.domain B.domain_le).hom x) := by
      intro x
      have h := congrArg (fun f => (CommRingCat.Hom.hom f) x) hkey
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
      exact h
    have e2 : (⊤ : ((Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ B.domain).toScheme.Opens)
        ≤ (q.resLE (H.subschemeι ⁻¹ᵁ U)
            ((Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ B.domain) hle)
            ⁻¹ᵁ (⊤ : (H.subschemeι ⁻¹ᵁ U).toScheme.Opens) := by simp
    have hres : (H.subschemeι ⁻¹ᵁ U).topIso.inv ≫
          Scheme.Hom.appTop (q.resLE (H.subschemeι ⁻¹ᵁ U)
            ((Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ B.domain) hle)
        = q.appLE (H.subschemeι ⁻¹ᵁ U)
            ((Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ B.domain) hle
          ≫ ((Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ B.domain).topIso.inv := by
      rw [← opensι_appLE_top_eq_topIso_inv (H.subschemeι ⁻¹ᵁ U),
        ← appLE_top_top_eq_appTop (q.resLE (H.subschemeι ⁻¹ᵁ U)
          ((Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ B.domain) hle) e2,
        Scheme.Hom.appLE_comp_appLE (q.resLE (H.subschemeι ⁻¹ᵁ U)
            ((Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ B.domain) hle)
          (H.subschemeι ⁻¹ᵁ U).ι (H.subschemeι ⁻¹ᵁ U) ⊤ ⊤ (Scheme.Opens.ι_preimage_self _).ge e2,
        ← opensι_appLE_top_eq_topIso_inv
          ((Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ B.domain),
        Scheme.Hom.appLE_comp_appLE
          ((Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ B.domain).ι q (H.subschemeι ⁻¹ᵁ U)
          ((Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ B.domain) ⊤ hle
          (Scheme.Opens.ι_preimage_self _).ge]
      exact Scheme.Hom.appLE_congr_hom hr _ _ _ _
    have hstar : ∀ y : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U),
        (Scheme.Hom.appTop (q.resLE (H.subschemeι ⁻¹ᵁ U)
            ((Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ B.domain) hle)).hom
          ((H.subschemeι ⁻¹ᵁ U).topIso.inv.hom y)
        = ((Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ B.domain).topIso.inv.hom
            ((q.appLE (H.subschemeι ⁻¹ᵁ U)
              ((Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ B.domain) hle).hom y) := by
      intro y
      have h := congrArg (fun f => (CommRingCat.Hom.hom f) y) hres
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
      exact h
    have hcond : (complOrderEmb m {a} i₀ ∈ S ∧ complOrderEmb m {a} i₀ ≠ s)
        ↔ (i₀ ∈ complEmbPreimage m S a ∧ i₀ ≠ s') := by
      rw [mem_complEmbPreimage]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun hh => h2 (by rw [hh, hs'])⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun hh => h2 ((complOrderEmb m {a}).injective (by rw [hh, hs']))⟩
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    rw [coordBlowupSubstMap_appTop_coord, hM i₀, hstar, hkeyfun,
      BlowupChart.appLE_coord B (complOrderEmb m {a} i₀)]
    by_cases hP : complOrderEmb m {a} i₀ ∈ S ∧ complOrderEmb m {a} i₀ ≠ s
    · rw [if_pos hP, if_pos (hcond.mp hP)]
      simp only [map_mul]
      rw [hL i₀, hL s', hs']
    · rw [if_neg hP, if_neg (fun hh => hP (hcond.mpr hh))]
      exact hL i₀
def BlowupChart.restrictToStrictTransform (B : BlowupChart π c S s)
    (hU : IsAffineOpen U) (hB : IsAffineOpen B.domain) (Z H : X.IdealSheafData)
    [QuasiCompact (strictTransformι π Z H)]
    (hs : s ∈ S) (hZ : restrictIdeal Z U = c.coordIdeal S)
    (a : Fin m) (ha : a ∈ S) (has : a ≠ s) (hH : restrictIdeal H U = c.coordIdeal {a})
    (s' : Fin (m - ({a} : Finset (Fin m)).card)) (hs' : complOrderEmb m {a} s' = s)
    (q : (Blowup.strictTransform π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (Blowup.strictTransform π Z H).subschemeι ≫ π) :
    BlowupChart q (c.restrictToSubscheme hU H {a} hH) (complEmbPreimage m S a) s' where
  domain := (Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ B.domain
  domain_le := strictTransform_preimage_domain_le_preimage B Z H q hq
  chart :=
    { map := (B.chart.restrictToSubscheme hB (Blowup.strictTransform π Z H) {a}
        (B.restrictIdeal_strictTransform_of_mem_of_ne Z H hs hZ a ha has hH)).map
      comp_struct :=
        restrictToSubscheme_map_comp_affineSpaceFinToSpec B hB Z H hs hZ a ha has hH q hq
      isEtale := (B.chart.restrictToSubscheme hB (Blowup.strictTransform π Z H) {a}
        (B.restrictIdeal_strictTransform_of_mem_of_ne Z H hs hZ a ha has hH)).isEtale }
  comm :=
    restrictToSubscheme_map_comp_coordBlowupSubstMap B hU hB Z H hs hZ a ha has hH s' hs' q hq
end FunctorialResolution.EmbeddedResolution
end


