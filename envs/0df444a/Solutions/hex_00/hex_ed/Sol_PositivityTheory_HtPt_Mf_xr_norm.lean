-- Prove2me | solution 1 for PositivityTheory.HtPt.Mf.xr_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:28:45.116357+00:00
-- url     : https://prove2.me/submissions/70c6fa79-78e9-4cfa-87e4-feab631e29d2

import Mathlib
import Definitions.hex_87.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrData
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ea.hex_36.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_MemEigSpOfMemHtDual
import Definitions.hex_47.hex_d6.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFullLevelAt
import Definitions.hex_e0.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsClopenSpecializationsGenPt
import Definitions.hex_f6.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermGenPtInjectiveRangeRegAt
import Definitions.hex_e2.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_EssFiniteTypeOfFiniteDimensional
import Definitions.hex_43.hex_76.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MfBase
import Definitions.hex_5c.hex_e0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MfCoords
import Theorems.hex_d5.hex_b8.Thm_PositivityTheory_HtPt_Mf_exists_point
import Theorems.hex_9e.hex_a0.Thm_PositivityTheory_HtPt_Mf_xr_coords
import Theorems.hex_6d.hex_77.Thm_PositivityTheory_HtPt_Mf_all_of_isDominant
import Theorems.hex_01.hex_fd.Thm_PositivityTheory_HtPt_Mf_isCptGen_of_isDominant
import Theorems.hex_2e.hex_aa.Thm_PositivityTheory_HtPt_Mf_genMap_point_mem
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_5b.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_NormAt_exists_point
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_65.hex_49.Thm_PositivityTheory_HtPt_Mf_bijective_iff_isIso_stalkMap
import Theorems.hex_9c.hex_e5.Thm_PositivityTheory_HtPt_Mf_xr_normal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.XR
open scoped CategoryTheory.Obj
open GlobalTheory.ProjSpace GlobalTheory.Points GlobalTheory.TuplePoint
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mf
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
namespace PositivityTheory.HtPt.Mf
theorem _root_.solution : ∀ (X : Scheme.{0}) (s : X ⟶ Sp ℤ), IsProjOver s → ∀ (Ω : Type) [Field Ω] [CharZero Ω] (ξ : Sp Ω ⟶ X), (Scheme.descResidueField (Scheme.stalkClosedPointTo ξ)).hom.Finite → ∃ (n : ℕ) (x : Fin n → Ω) (M : PModel ℤ x) (π : M.X ⟶ X), Flat.NormalCpt M.ξ ∧ IsFinite π ∧ M.ξ ≫ π = ξ := by
  intro X s hproj Ω _ _ ξ hfin
  obtain ⟨N, i, hi_ci, hstr⟩ := hproj
  have hy : (ξ ≫ i) ≫ PSpace.str ℤ N = spMap (algebraMap ℤ Ω) := specZIsTerminal.hom_ext _ _
  obtain ⟨t, ht, hpt⟩ := exists_point (ξ ≫ i) hy
  have hrange : ∀ k, (Scheme.descResidueField (Scheme.stalkClosedPointTo ξ)).hom k ∈
      GlobalTheory.TupleNorm.ratioField ℤ t := by
    intro k
    obtain ⟨g, rfl⟩ := X.residue_surjective _ k
    have e1 : (Scheme.descResidueField (Scheme.stalkClosedPointTo ξ)).hom ((X.residue _).hom g) =
        (Scheme.stalkClosedPointTo ξ).hom g := by
      rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Scheme.residue_descResidueField]
    rw [e1]
    obtain ⟨g', rfl⟩ := i.stalkMap_surjective _ g
    have e2 : (Scheme.stalkClosedPointTo ξ).hom ((i.stalkMap _).hom g') =
        (Scheme.stalkClosedPointTo (ξ ≫ i)).hom g' := by
      rw [Scheme.stalkClosedPointTo_comp]
      rfl
    rw [e2]
    have key : ∀ (g₁ g₂ : Sp Ω ⟶ PSpace ℤ N) (_ : g₁ = g₂)
        (b : (PSpace ℤ N).presheaf.stalk (g₁ (IsLocalRing.closedPoint Ω))),
        ∃ b', (Scheme.stalkClosedPointTo g₂).hom b' = (Scheme.stalkClosedPointTo g₁).hom b := by
      rintro g₁ g₂ rfl b
      exact ⟨b, rfl⟩
    obtain ⟨b', hb'⟩ := key _ _ hpt g'
    rw [← hb']
    have hq := genMap_point_mem (⟨GlobalTheory.CompanionTheory.Ar.genPt (point ℤ t ht), specializes_refl _⟩ : Cpt (point ℤ t ht)) b'
    have e3 : genMap (point ℤ t ht) ⟨GlobalTheory.CompanionTheory.Ar.genPt (point ℤ t ht), specializes_refl _⟩ b' =
        (Scheme.stalkClosedPointTo (point ℤ t ht)).hom b' := by
      have h4 := congrArg (fun φ => (φ ≫ Scheme.stalkClosedPointTo (point ℤ t ht)).hom b')
        (TopCat.Presheaf.stalkSpecializes_refl (PSpace ℤ N).presheaf (GlobalTheory.CompanionTheory.Ar.genPt (point ℤ t ht)))
      simp only [Category.id_comp] at h4
      exact h4
    rwa [e3] at hq
  haveI hFD : FiniteDimensional (GlobalTheory.TupleNorm.ratioField ℤ t) Ω := by
    let d' := (Scheme.descResidueField (Scheme.stalkClosedPointTo ξ)).hom.codRestrict
      (GlobalTheory.TupleNorm.ratioField ℤ t) hrange
    have hcomp : (algebraMap (GlobalTheory.TupleNorm.ratioField ℤ t) Ω).comp d' =
        (Scheme.descResidueField (Scheme.stalkClosedPointTo ξ)).hom := rfl
    rw [← hcomp] at hfin
    exact RingHom.finite_algebraMap.mp (RingHom.Finite.of_comp_finite hfin)
  haveI : Algebra.EssFiniteType ℤ Ω := GlobalTheory.TupleNorm.essFiniteType_of_finiteDimensional ℤ t ht
  let ν := GlobalTheory.TupleNorm.nmPoint ℤ t ht
  haveI : AlgebraicGeometry.IsIntegral (GlobalTheory.TupleNorm.Nm ℤ t ht) := GlobalTheory.TupleNorm.isIntegral_Nm ℤ t ht
  have hsupp := Scheme.Hom.support_ker ν
  rw [Scheme.Hom.ker_toNormalization, Scheme.IdealSheafData.support_bot] at hsupp
  haveI hdom : IsDominant ν := ⟨by
    rw [DenseRange, dense_iff_closure_eq, ← hsupp]
    simp⟩
  have hall := all_of_isDominant ν
  have hbij := (bijective_iff_isIso_stalkMap ν (IsLocalRing.closedPoint Ω)).mpr
    (GlobalTheory.TupleNorm.isIso_stalkMap_nmPoint ℤ t ht _)
  have hgen : IsCptGen ν := isCptGen_of_isDominant ν hbij
  obtain ⟨n, x, htie⟩ := xr_coords ℤ _ (GlobalTheory.TupleNorm.str ℤ t ht) (GlobalTheory.TupleNorm.isProjOver_str ℤ t ht)
    Ω ν hgen (GlobalTheory.TupleNorm.nmPoint_str ℤ t ht)
  have hnorm : Flat.NormalCpt ν :=
    ((xr_normal _ Ω ν hgen hall).2).mpr (GlobalTheory.TupleNorm.isNormalScheme_Nm ℤ t ht)
  have hker : i.ker ≤ (GlobalTheory.TupleNorm.clι ℤ t ht).ker := by
    rw [GlobalTheory.TupleNorm.clι, Scheme.Hom.imageι, Scheme.IdealSheafData.ker_subschemeι, ← hpt]
    exact Scheme.Hom.le_ker_comp ξ i
  let l := IsClosedImmersion.lift i (GlobalTheory.TupleNorm.clι ℤ t ht) hker
  have hl : l ≫ i = GlobalTheory.TupleNorm.clι ℤ t ht := IsClosedImmersion.lift_fac _ _ _
  haveI : IsClosedImmersion l := by
    haveI : IsClosedImmersion (l ≫ i) := by
      rw [hl]
      infer_instance
    exact IsClosedImmersion.of_comp_isClosedImmersion l i
  haveI : IsFinite (GlobalTheory.TupleNorm.toCl ℤ t ht) := GlobalTheory.TupleNorm.isFinite_toCl ℤ t ht
  refine ⟨n, x, ⟨_, ν, GlobalTheory.TupleNorm.str ℤ t ht, GlobalTheory.TupleNorm.nmPoint_str ℤ t ht, hall, htie⟩,
    GlobalTheory.TupleNorm.toCl ℤ t ht ≫ l, hnorm, inferInstance, ?_⟩
  show ν ≫ GlobalTheory.TupleNorm.toCl ℤ t ht ≫ l = ξ
  rw [← cancel_mono i, Category.assoc, Category.assoc, hl, hpt]
  exact GlobalTheory.TupleNorm.nmPoint_toProj ℤ t ht
end PositivityTheory.HtPt.Mf
