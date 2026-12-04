-- Prove2me | solution 1 for GlobalTheory.basisAlong_of_independent_fibres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:23:29.041481+00:00
-- url     : https://prove2.me/submissions/4f2c9b2e-c272-4151-b550-c835db91ea51

import Mathlib
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HasBasisOfBasis
import Definitions.hex_89.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueCombOfIndependentSpecialFibre
import Definitions.hex_37.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BasisAlongOfIndependentFibres
import Theorems.hex_ad.hex_c7.Thm_GlobalTheory_TraitBasis_existsUnique_comb
import Theorems.hex_3d.hex_01.Thm_GlobalTheory_GenericSectionBasis_HasBasis_of_iso
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_GenericSectionBasis_exists_comb
import Theorems.hex_88.hex_fd.Thm_GlobalTheory_GenericSectionBasis_hasBasis_field
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_7f.hex_24.Thm_GlobalTheory_SaturatedSections_existsUnique_comb
import Theorems.hex_9c.hex_41.Thm_GlobalTheory_SaturatedSections_exists_comb
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_01.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_iso_linComb
import Theorems.hex_79.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_ext_val
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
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
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.GenericSectionBasis
open GlobalTheory.TraitBasis
namespace GlobalTheory
theorem _root_.solution : Out.Laws → ∀ (Z : Scheme.{0}) (G : Over Z) [GrpObj G] (L : LB G.left) (N n : ℕ) (T : Over Z) (b : Fin n → LB.Sec (Out.LPow G L (N : ℤ) T)), L.IsLB → IsSemiAbelian G → 1 ≤ N → (∀ (K : Type) [Field K] [IsAlgClosed K] (x : Sp K ⟶ T.left) (c : Fin n → K), (∀ (g : Sp K ⟶ (T ⊗ G).left) j, g ≫ (fst T G).left = x → ∑ i, c i * valF g _ ((b i).f j) = 0) → c = 0) → ∀ (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W], GlobalTheory.LN.CDvr W → ∀ (χ : Sp W ⟶ T.left) (A : Out.PolAV (Sp (FractionRing W))) (φ : A.A.left ⟶ G.left), IsGrpPullback A.A G (Out.jK W ≫ χ ≫ T.hom) φ → LBIso A.L (L.pull φ) → n = N ^ A.g → GlobalTheory.LN.BasisAlong G L N (Over.homMk χ rfl : Over.mk (χ ≫ T.hom) ⟶ T) b := by
  intro laws Z G _ L N n T b hL hG hN H W _ _ _ hW χ A φ hφ hiso hn t
  have := hW.1
  have := hG.smooth
  let T' : Over Z := Over.mk (χ ≫ T.hom)
  let h : T' ⟶ T := Over.homMk χ rfl
  have P₀ : IsPullback (snd T G).left (fst T G).left G.hom T.hom := (IsPullback.of_hasPullback T.hom G.hom).flip
  have P₁ : IsPullback (snd T' G).left (fst T' G).left G.hom (χ ≫ T.hom) :=
    (IsPullback.of_hasPullback T'.hom G.hom).flip
  have e₁ : (h ▷ G).left ≫ (snd T G).left = (snd T' G).left := congrArg CommaMorphism.left (whiskerRight_snd h G)
  have e₂ : (h ▷ G).left ≫ (fst T G).left = (fst T' G).left ≫ χ :=
    congrArg CommaMorphism.left (whiskerRight_fst h G)
  have hp : IsPullback (h ▷ G).left (fst T' G).left (fst T G).left χ :=
    IsPullback.of_right (by rw [e₁]; exact P₁) e₂ P₀
  let ρ : A.A.left ⟶ (T' ⊗ G).left := P₁.lift φ (A.A.hom ≫ Out.jK W) (hφ.1.w.trans (Category.assoc _ _ _).symm)
  have r₁ : ρ ≫ (snd T' G).left = φ := P₁.lift_fst _ _ _
  have hρ : IsPullback ρ A.A.hom (fst T' G).left (Out.jK W) :=
    IsPullback.of_right (by rw [r₁]; exact hφ.1) (P₁.lift_snd _ _ _) P₁
  have : Flat (X := (T' ⊗ G).left) (Y := Sp W) (fst T' G).left :=
    MorphismProperty.of_isPullback (P := @Flat) P₁ inferInstance
  have hb : HasBasis (LB.LinComb L (fun _ : Fin 1 => φ) (fun _ => (N : ℤ))) A.A.hom n := by
    obtain ⟨w, hw⟩ := hiso
    have i := iso_linComb ((isGen_iff w).1 hw) (fun _ : Fin 1 => 𝟙 A.A.left) (fun _ => (N : ℤ))
    simp only [Category.id_comp] at i
    rw [hn]
    exact (hasBasis_field A N laws.secBaseChange hN).of_iso (DVR.linComb_isLB L hL _ _)
      (DVR.linComb_isLB _ A.isLB _ _) i.symm
  choose s hs using fun i => exists_pull_gs (b i) (h ▷ G).left (fun _ : Fin 1 => (snd T' G).left) (fun _ => e₁)
  have main := TraitBasis.existsUnique_comb hL (snd T G).left (fst T G).left (N : ℤ) b H hp hρ e₁ r₁ hb s hs t
  let ε : W ≃+* Γ(Sp W, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of W)).symm.commRingCatIsoToRingEquiv
  have key : ∀ c : Fin n → W, IsComb (fst T' G).left s c t ↔ GlobalTheory.LN.Lin G L N h b (fun i => ε (c i)) t := fun c => by
    obtain ⟨u, hu⟩ := GenericSectionBasis.exists_comb (F := W) (fst T' G).left s c
    have ev : ∀ (z : (T' ⊗ G).left) J, Good L z J →
        sval (L := L) (φ := fun _ : Fin 1 => (snd T' G).left) (ε := fun _ => (N : ℤ)) u (𝟙 _) z J =
        ∑ i, gs (fst T' G).left z ⊤ (ε (c i)) *
          sval (L := L) (φ := fun _ : Fin 1 => (snd T G).left) (ε := fun _ => (N : ℤ)) (b i) (h ▷ G).left z J := by
      intro z J hJ
      have hm := hJ.mem (fun _ : Fin 1 => (snd T' G).left) (𝟙 _)
      refine (congrArg (gs (𝟙 _) z _) (hu _)).trans ((gs_comb (F := W) (fst T' G).left s c (𝟙 _) z _ hm).trans ?_)
      refine Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·) ?_ ?_
      · rw [Category.id_comp]; rfl
      · refine (hs i _ (𝟙 _) z _ hm).trans ?_
        rw [sval_of (b i) (h ▷ G).left z J (fun _ => J (𝟙 _ ≫ (snd T' G).left))
          (fun _ => by rw [e₁, Category.id_comp]), Category.id_comp (h ▷ G).left]
    constructor
    · intro hc z J hJ
      refine Eq.trans ?_ (ev z J hJ)
      exact congrArg (gs (𝟙 _) z _) ((hc _).trans (hu _).symm)
    · intro hc j
      exact (sec_ext_val hL (fun y J hJ => (hc y J hJ).trans (ev y J hJ).symm) j).trans (hu j)
  obtain ⟨c, hc, hu⟩ := main
  refine ⟨fun i => ε (c i), (key c).1 hc, fun c' hc' => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d : Fin n → W, c' = fun i => ε (d i) :=
    ⟨fun i => ε.symm (c' i), funext fun i => (ε.apply_symm_apply _).symm⟩
  rw [hu d ((key d).2 hc')]
end GlobalTheory
