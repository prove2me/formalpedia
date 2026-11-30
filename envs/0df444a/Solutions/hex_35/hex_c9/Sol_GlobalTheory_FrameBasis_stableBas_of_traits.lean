-- Prove2me | solution 1 for GlobalTheory.FrameBasis.stableBas_of_traits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:38:15.519444+00:00
-- url     : https://prove2.me/submissions/0e8b0ad1-ff15-4dd6-9719-67289e6e3d5c

import Mathlib
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_a3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ThetaGrpActsLinearly
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecMInvariantEqBotOrUnivAtGeometricPoint
import Definitions.hex_e4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSectionsSpanAffine
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_06.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenConnectedComponentOfNoetherianSpace
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqClosedPointOfNotMemRange
import Definitions.hex_d7.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsStableBasOfPullback
import Theorems.hex_7e.hex_70.Thm_GlobalTheory_FrameBasis_isBas_iff_existsUnique
import Theorems.hex_54.hex_20.Thm_GlobalTheory_FrameBasis_IsBas_card_eq
import Theorems.hex_f1.hex_d1.Thm_GlobalTheory_FrameBasis_IsBas_iff_det
import Theorems.hex_1c.hex_48.Thm_GlobalTheory_FrameBasis_isBas_of_local
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_c8.hex_11.Thm_GlobalTheory_SecAff_exists_lift
import Theorems.hex_e2.hex_b7.Thm_GlobalTheory_SecAff_isUnit_pa
import Theorems.hex_ed.hex_0f.Thm_GlobalTheory_SecAff_pull_pull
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.FrameBasis
open GlobalTheory.SecAff GlobalTheory.LN GlobalTheory.ThetaAct GlobalTheory.GeomPointSections
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {a : ℤ} {T T' : Over S}
namespace GlobalTheory.FrameBasis
theorem _root_.solution [IsProper A.hom] (hL : L.IsLB) {n : ℕ} (b : Fin n → SecM A L a T)
    (loc : ∀ p : S, ∃ (T₀ : Over S) (m : ℕ) (e : Fin m → SecM A L a T₀), IsOpenImmersion T₀.hom ∧
      p ∈ Set.range T₀.hom ∧ StableBas e)
    (tr : ∀ p : T.left, ∃ (W : Type) (_ : CommRing W) (_ : IsLocalRing W) (χ : Sp W ⟶ T.left),
      χ (IsLocalRing.closedPoint W) = p ∧ IsBas Γ(Sp W, ⊤)
        fun i => pull A L a (Over.homMk χ rfl : Over.mk (χ ≫ T.hom) ⟶ T) (b i)) : StableBas b := by
  intro T' _ h
  refine isBas_of_local hL _ fun x => ?_
  obtain ⟨T₀, m, e, _, hp, he⟩ := loc (T.hom (h.left x))
  obtain ⟨V, hV, hxV, hVO⟩ := exists_isAffineOpen_mem_and_subset (X := T.left) (x := h.left x)
    (U := T.hom ⁻¹ᵁ T₀.hom.opensRange) hp
  have : IsAffine (overRes V).left := hV
  have hrange : Set.range (V.ι ≫ T.hom) ⊆ Set.range T₀.hom := by
    rintro _ ⟨y, rfl⟩
    exact hVO y.2
  let k : overRes V ⟶ T₀ := Over.homMk (IsOpenImmersion.lift T₀.hom (V.ι ≫ T.hom) hrange)
    (IsOpenImmersion.lift_fac _ _ _)
  choose P hP using fun i => (((isBas_iff_existsUnique _).1 (he _ k)) (pull A L a (overResι V) (b i))).exists
  have hP' : ∀ {T'' : Over S} (u : T'' ⟶ overRes V) i, pull A L a (u ≫ overResι V) (b i) =
      ∑ j, pa u.left (V := ⊤) (le_pre_top _) (P i j) • pull A L a (u ≫ k) (e j) := fun u i => by
    rw [← pull_pull, hP, map_sum]
    simp only [map_smulₛₗ, pull_pull]
  obtain ⟨W, _, _, χ, hχ, hW⟩ := tr (h.left x)
  obtain ⟨u₀, hu₀⟩ := exists_lift (Over.homMk χ rfl : Over.mk (χ ≫ T.hom) ⟶ T) V (fun y =>
    (congrArg (fun U => y ∈ U) (Scheme.preimage_eq_top_of_closedPoint_mem χ (U := V) (hχ ▸ hxV))).mpr trivial)
  have : IsAffine (Over.mk (χ ≫ T.hom)).left := inferInstanceAs (IsAffine (Sp W))
  have hW' : IsBas Γ((Over.mk (χ ≫ T.hom)).left, ⊤) fun i => pull A L a (u₀ ≫ overResι V) (b i) := by
    rw [hu₀]; exact hW
  have : Nontrivial Γ((Over.mk (χ ≫ T.hom)).left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of W)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  obtain rfl : m = n := (he _ (u₀ ≫ k)).card_eq hW'
  have hdet : ∀ {T'' : Over S} [IsAffine T''.left] (u : T'' ⟶ overRes V),
      IsBas Γ(T''.left, ⊤) (fun i => pull A L a (u ≫ overResι V) (b i)) ↔
        IsUnit (pa u.left (V := ⊤) (le_pre_top _) (Matrix.det (Matrix.of P))) := fun u => by
    rw [RingHom.map_det]
    exact (he _ (u ≫ k)).iff_det _ (hP' u)
  let d : Γ((overRes V).left, ⊤) := Matrix.det (Matrix.of P)
  have hd : u₀.left (IsLocalRing.closedPoint W) ∈ (overRes V).left.basicOpen d := by
    have e₁ := Scheme.basicOpen_appLE u₀.left ⊤ ⊤ (le_pre_top _) d
    have e₂ := (Over.mk (χ ≫ T.hom)).left.basicOpen_of_isUnit ((hdet u₀).1 hW')
    exact ((e₁.symm.trans e₂).ge trivial).2
  have hx : x ∈ h.left ⁻¹ᵁ ((overResι V).left ''ᵁ (overRes V).left.basicOpen d) :=
    ⟨_, hd, (congrArg (fun q => q.left (IsLocalRing.closedPoint W)) hu₀).trans hχ⟩
  obtain ⟨r, hr, hxr⟩ := (isAffineOpen_top T'.left).exists_basicOpen_le ⟨x, hx⟩ trivial
  refine ⟨r, hxr, ?_⟩
  have : IsAffine (overRes (T'.left.basicOpen r)).left := (isAffineOpen_top T'.left).basicOpen r
  obtain ⟨u, hu⟩ := exists_lift (overResι (T'.left.basicOpen r) ≫ h) V (fun y => by
    obtain ⟨q, -, hq⟩ := hr y.2
    exact (congrArg (· ∈ V) hq).mp q.2)
  simp only [pull_pull]
  rw [← hu]
  refine (hdet u).2 (isUnit_pa u d fun y => ?_)
  obtain ⟨q, hq, hq'⟩ := hr y.2
  have : q = u.left y := (overResι V).left.isOpenEmbedding.injective
    (hq'.trans (congrArg (fun q => q.left y) hu).symm)
  exact this ▸ hq
end GlobalTheory.FrameBasis
