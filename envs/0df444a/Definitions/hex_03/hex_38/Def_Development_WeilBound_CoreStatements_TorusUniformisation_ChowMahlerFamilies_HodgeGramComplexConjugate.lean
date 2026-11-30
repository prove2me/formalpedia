-- Prove2me | Definitions.hex_03.hex_38.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_HodgeGramComplexConjugate
-- name    : Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_HodgeGramComplexConjugate
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:49:36.643848+00:00
-- url     : https://prove2.me/theorems/0338e7bc-ece1-4e30-9a3d-f34b41eac781
-- title:
--   Hodge Gram Complex Conjugate
-- statement:
--   Definitions and structural lemmas for Hodge Gram Complex Conjugate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/HodgeGramComplexConjugate.lean

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_d0.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ConstPullback
import Theorems.hex_ed.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_Flat_TrivRed_mono
import Theorems.hex_1e.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZUnit_inv
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_94.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_amplePt
import Theorems.hex_d9.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_chartPull
import Theorems.hex_9c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_cocycle
import Theorems.hex_1c.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_3b.hex_33.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_isAb_pullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul


set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
namespace PositivityTheory.Xgn.HodgeGramConjugation
open scoped CategoryTheory.Obj
theorem val_spMap {R R' : Type} [CommRing R] [CommRing R'] {X : Scheme.{0}} (σ : R →+* R') (x : Sp R ⟶ X)
    (U : X.Opens) (h : ⊤ ≤ x ⁻¹ᵁ U) (h' : ⊤ ≤ (spMap σ ≫ x) ⁻¹ᵁ U) (f : Γ(X, U)) :
    (Scheme.ΓSpecIso (CommRingCat.of R')).hom.hom (((spMap σ ≫ x).appLE U ⊤ h').hom f) =
      σ ((Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom ((x.appLE U ⊤ h).hom f)) := by
  have e := Scheme.Hom.appLE_comp_appLE (spMap σ) x U ⊤ ⊤ h le_top
  have e' : (spMap σ).appLE ⊤ ⊤ le_top = (spMap σ).appTop := (Scheme.Hom.app_eq_appLE _).symm
  rw [← e, e']
  exact congrArg (fun q => q.hom ((x.appLE U ⊤ h).hom f))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom σ))
theorem appLE_comp {T X Y : Scheme.{0}} (x : T ⟶ Y) (ψ : Y ⟶ X) (U : X.Opens) (V : Y.Opens) (e : V ≤ ψ ⁻¹ᵁ U)
    (h : ⊤ ≤ x ⁻¹ᵁ V) (h' : ⊤ ≤ (x ≫ ψ) ⁻¹ᵁ U) (f : Γ(X, U)) :
    ((x ≫ ψ).appLE U ⊤ h').hom f = (x.appLE V ⊤ h).hom ((ψ.appLE U V e).hom f) := by
  rw [← Scheme.Hom.appLE_comp_appLE x ψ U V ⊤ e h]
  rfl
theorem top_le_invol {T X : Scheme.{0}} {c : T ⟶ T} (hc : c ≫ c = 𝟙 T) (x : T ⟶ X) (U : X.Opens) :
    ⊤ ≤ (c ≫ x) ⁻¹ᵁ U ↔ ⊤ ≤ x ⁻¹ᵁ U := by
  have k : ∀ y : T ⟶ X, ⊤ ≤ y ⁻¹ᵁ U → ⊤ ≤ (c ≫ y) ⁻¹ᵁ U := fun y hy t _ => hy (show c t ∈ (⊤ : T.Opens) from trivial)
  refine ⟨fun h => ?_, k x⟩
  have := k _ h
  rwa [← Category.assoc, hc, Category.id_comp] at this
abbrev cj : Sp ℂ ⟶ Sp ℂ := spMap (starRingEnd ℂ)
abbrev dj : Sp (DualNumber ℂ) ⟶ Sp (DualNumber ℂ) := spMap (dualMap (starRingEnd ℂ))
theorem cj_cj : cj ≫ cj = 𝟙 _ := by
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext z
  simp
theorem dj_eps : dj ≫ spMap (algebraMap ℂ (DualNumber ℂ)) = spMap (algebraMap ℂ (DualNumber ℂ)) ≫ cj := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
  show dualMap (starRingEnd ℂ) (algebraMap ℂ (DualNumber ℂ) z) = algebraMap ℂ (DualNumber ℂ) (starRingEnd ℂ z)
  ext <;> simp [dualMap, TrivSqZeroExt.algebraMap_eq_inl]
theorem valAt'_cj {X : Scheme.{0}} (x : Sp ℂ ⟶ X) (U : X.Opens) (f : Γ(X, U)) :
    valAt' (cj ≫ x) U f = star (valAt' x U f) := by
  unfold valAt'
  by_cases h : ⊤ ≤ x ⁻¹ᵁ U
  · rw [dif_pos h, dif_pos ((top_le_invol cj_cj x U).2 h)]
    exact val_spMap _ x U h _ f
  · rw [dif_neg h, dif_neg (fun h' => h ((top_le_invol cj_cj x U).1 h')), star_zero]
theorem valAt'_comp {X Y : Scheme.{0}} (x : Sp ℂ ⟶ Y) (ψ : Y ⟶ X) (U : X.Opens) (f : Γ(X, U)) :
    valAt' (x ≫ ψ) U f = valAt' x (ψ ⁻¹ᵁ U) ((ψ.appLE U _ le_rfl).hom f) := by
  unfold valAt'
  by_cases h : ⊤ ≤ x ⁻¹ᵁ (ψ ⁻¹ᵁ U)
  · rw [dif_pos h, dif_pos (show ⊤ ≤ (x ≫ ψ) ⁻¹ᵁ U from h)]
    unfold valAt
    rw [appLE_comp x ψ U _ le_rfl h]
  · rw [dif_neg h, dif_neg (show ¬ ⊤ ≤ (x ≫ ψ) ⁻¹ᵁ U from h)]
theorem top_le_pull {T X Y : Scheme.{0}} (L : LB X) (x : T ⟶ Y) (ψ : Y ⟶ X) (J : PUnit → L.ι) :
    ⊤ ≤ x ⁻¹ᵁ (L.pull ψ).U J ↔ ⊤ ≤ (x ≫ ψ) ⁻¹ᵁ L.U (J PUnit.unit) :=
  ⟨fun h t ht => (mem_pull (F := ψ) (x := x t)).1 (h ht), fun h t ht => (mem_pull (F := ψ) (x := x t)).2 (h ht)⟩
theorem valAt'_pull_g {X Y : Scheme.{0}} (L : LB X) (x : Sp ℂ ⟶ Y) (ψ : Y ⟶ X) (I J : PUnit → L.ι)
    (h : ⊤ ≤ x ⁻¹ᵁ ((L.pull ψ).U I ⊓ (L.pull ψ).U J)) :
    valAt' x ((L.pull ψ).U I ⊓ (L.pull ψ).U J) ((L.pull ψ).g I J).val =
      valAt' (x ≫ ψ) (L.U (I PUnit.unit) ⊓ L.U (J PUnit.unit)) (L.g (I PUnit.unit) (J PUnit.unit)).val := by
  have le : (L.pull ψ).U I ⊓ (L.pull ψ).U J ≤ ψ ⁻¹ᵁ (L.U (I PUnit.unit) ⊓ L.U (J PUnit.unit)) :=
    fun y hy => ⟨mem_pull.1 hy.1, mem_pull.1 hy.2⟩
  have h' : ⊤ ≤ (x ≫ ψ) ⁻¹ᵁ (L.U (I PUnit.unit) ⊓ L.U (J PUnit.unit)) := fun t ht => le (h ht)
  unfold valAt'
  rw [dif_pos h, dif_pos h']
  unfold valAt
  rw [appLE_comp x ψ _ _ le h h']
  congr 2
  have e : (L.pull ψ).g I J = res le (pullU ψ _ (L.g (I PUnit.unit) (J PUnit.unit))) := by
    have k : ∀ {M : Type} [CommGroup M] (a : PUnit.{1} → M), ∏ i, a i ^ (1 : ℤ) = a PUnit.unit := fun a => by
      rw [Fintype.prod_unique, zpow_one]
    exact k (fun _ => res le (pullU ψ _ (L.g (I PUnit.unit) (J PUnit.unit))))
  rw [e]
  rfl
theorem diffOn_star {g : ℕ} {F : (Fin g → ℂ) → ℂ} {s : Set (Fin g → ℂ)} (hs : IsOpen s) (hF : DifferentiableOn ℂ F s) :
    DifferentiableOn ℂ (fun z => star (F (star z))) {z | star z ∈ s} := by
  intro z hz
  have := (hF.differentiableAt (hs.mem_nhds hz)).star_star
  rw [star_star] at this
  exact this.differentiableWithinAt
theorem lbIso_refl {X : Scheme.{0}} {M : LB X} (hM : M.IsLB) : LBIso M M := by
  refine ⟨⟨fun p => M.g p.1 p.2⟩, fun p q => unit_ext fun y hy => ?_⟩
  refine (gm_res _ y _ hy _).trans (Eq.symm ((map_mul _ _ _).trans ((congrArg₂ (· * ·) (gm_div M M (𝟙 X) y p q hy)
    (gm_res _ y _ hy _)).trans ?_)))
  have e₁ := gm_cocycle hM (𝟙 X) y (i := p.1) (j := q.1) (k := q.2) hy.1.1 hy.2.1 hy.2.2
  have e₂ := gm_cocycle hM (𝟙 X) y (i := p.1) (j := p.2) (k := q.2) hy.1.1 hy.1.2 hy.2.2
  show gm (𝟙 X) y _ (M.g p.1 q.1) * (gm (𝟙 X) y _ (M.g p.2 q.2))⁻¹ * gm (𝟙 X) y _ (M.g q.1 q.2) =
    gm (𝟙 X) y _ (M.g p.1 p.2)
  rw [mul_right_comm, e₁, ← e₂, mul_inv_cancel_right]
section Grp
variable {S S' : Scheme.{0}} {f : S' ⟶ S} {A : Over S} {A' : Over S'} [GrpObj A] [GrpObj A'] {φ : A'.left ⟶ A.left}
theorem inv_comm (h : IsGrpPullback A' A f φ) :
    (GrpObj.inv : A' ⟶ A').left ≫ φ = φ ≫ (GrpObj.inv : A ⟶ A).left := by
  have e := congrArg (fun z => z.left) (map_inv (pushHom h A') (𝟙 A'))
  have e₁ : (𝟙 A' : A' ⟶ A')⁻¹ = GrpObj.inv := by rw [Hom.inv_def]; simp
  rw [e₁] at e
  refine e.trans ?_
  rw [Hom.inv_def, Over.comp_left]
  show (𝟙 _ ≫ φ) ≫ _ = _
  rw [Category.id_comp]
theorem rigid_pull [IsCommMonObj A] [IsCommMonObj A'] (h : IsGrpPullback A' A f φ) {L : LB A.left} (hL : Out.Rigidified A L) :
    Out.Rigidified A' (L.pull φ) := by
  obtain ⟨t, ht⟩ := hL
  exact gen_chartPull (chartPullLinComb L φ (fun _ : PUnit => eSec A') (fun _ => eSec A) (fun _ => 1) f
    fun _ => (cubeMapOf h).e_comm) t ht
theorem sym_pull (h : IsGrpPullback A' A f φ) {L : LB A.left} (hL : Out.Sym A L) : Out.Sym A' (L.pull φ) := by
  intro s
  obtain ⟨U, hU, t, ht⟩ := hL (f s)
  refine ⟨f ⁻¹ᵁ U, hU, ?_⟩
  have le : A'.hom ⁻¹ᵁ (f ⁻¹ᵁ U) ≤ φ ⁻¹ᵁ (A.hom ⁻¹ᵁ U) := fun y hy => (congrArg (fun q => q y ∈ U) h.1.w).mpr hy
  have hψ := Scheme.Hom.resLE_comp_ι φ le
  refine gen_chartPull (chartPullLinComb L φ _ _ _ (φ.resLE _ _ le) fun k => ?_) t ht
  fin_cases k
  · show (_ ≫ _) ≫ φ = _ ≫ _ ≫ _
    rw [Category.assoc, inv_comm h, ← Category.assoc, ← hψ, Category.assoc]
  · exact hψ.symm
end Grp
def pullPol {S : Scheme.{0}} {K : Type} [Field K] (f : Sp K ⟶ S) (P : Out.PolAV S) : Out.PolAV (Sp K) where
  A := (Over.pullback f).obj P.A
  isAb := Out.TLinPf.isAb_pullback f P.A P.isAb
  g := P.g
  smoothDim :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := P.g)).of_isPullback (.of_hasPullback _ f) P.smoothDim
  L := P.L.pull (pullback.fst P.A.hom f)
  isLB := pull_isLB P.isLB _
  rigid := rigid_pull (isGrpPullback_pullback P.A f) P.rigid
  sym := sym_pull (isGrpPullback_pullback P.A f) P.sym
  ample := (amplePt S K f P.A _ _ (isGrpPullback_pullback P.A f) P.L _ P.isLB (pull_isLB P.isLB _)
    (lbIso_refl (pull_isLB P.isLB _)) P.ample P.ktriv).1
  ktriv := (amplePt S K f P.A _ _ (isGrpPullback_pullback P.A f) P.L _ P.isLB (pull_isLB P.isLB _)
    (lbIso_refl (pull_isLB P.isLB _)) P.ample P.ktriv).2
section Conj
variable {A A' : Over (Sp ℂ)} [GrpObj A] [GrpObj A'] {φ : A'.left ⟶ A.left} [IsIso φ]
theorem inv_hom (h : IsGrpPullback A' A cj φ) : inv φ ≫ A'.hom = A.hom ≫ cj := by
  rw [IsIso.inv_comp_eq, ← Category.assoc, h.1.w, Category.assoc, cj_cj, Category.comp_id]
def twPt (h : IsGrpPullback A' A cj φ) (y : 𝟙_ (Over (Sp ℂ)) ⟶ A) : 𝟙_ (Over (Sp ℂ)) ⟶ A' :=
  Over.homMk (cj ≫ y.left ≫ inv φ) (by
    have e : y.left ≫ A.hom = 𝟙 _ := Over.w y
    show (cj ≫ y.left ≫ inv φ) ≫ A'.hom = 𝟙 _
    rw [Category.assoc, Category.assoc, inv_hom h, reassoc_of% e, cj_cj])
theorem twPt_left (h : IsGrpPullback A' A cj φ) (y : 𝟙_ (Over (Sp ℂ)) ⟶ A) :
    (twPt h y).left = cj ≫ y.left ≫ inv φ := rfl
theorem twPt_comp (h : IsGrpPullback A' A cj φ) (y : 𝟙_ (Over (Sp ℂ)) ⟶ A) :
    (twPt h y).left ≫ φ = cj ≫ y.left := by
  rw [twPt_left]
  erw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
theorem twPt_mul (h : IsGrpPullback A' A cj φ) (x y : 𝟙_ (Over (Sp ℂ)) ⟶ A) :
    twPt h (x * y) = twPt h x * twPt h y := by
  let U : Over.mk ((𝟙_ (Over (Sp ℂ))).hom ≫ cj) ⟶ 𝟙_ (Over (Sp ℂ)) :=
    Over.homMk cj ((Category.comp_id _).trans (Category.id_comp _).symm)
  have e := h.2 _ (twPt h x) (twPt h y) (U ≫ x) (U ≫ y) (twPt_comp h x).symm (twPt_comp h y).symm
  rw [← MonObj.comp_mul] at e
  refine Over.OverMorphism.ext ((cancel_mono φ).1 ?_)
  exact (twPt_comp h _).trans e
theorem twPt_inj (h : IsGrpPullback A' A cj φ) : Function.Injective (twPt h) := by
  intro x y e
  have e₁ : cj ≫ x.left = cj ≫ y.left := by rw [← twPt_comp h, ← twPt_comp h, e]
  have e₂ := congrArg (cj ≫ ·) e₁
  simp only [← Category.assoc, cj_cj, Category.id_comp] at e₂
  exact Over.OverMorphism.ext e₂
theorem twPt_surj (h : IsGrpPullback A' A cj φ) : Function.Surjective (twPt h) := by
  intro y
  have e : y.left ≫ A'.hom = 𝟙 _ := Over.w y
  refine ⟨Over.homMk (cj ≫ y.left ≫ φ) ?_, Over.OverMorphism.ext ?_⟩
  · show (cj ≫ y.left ≫ φ) ≫ A.hom = 𝟙 _
    rw [Category.assoc, Category.assoc, h.1.w, reassoc_of% e, cj_cj]
  · show cj ≫ (cj ≫ y.left ≫ φ) ≫ inv φ = y.left
    rw [Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id, ← Category.assoc, cj_cj, Category.id_comp]
theorem twPt_eq_one (h : IsGrpPullback A' A cj φ) (y : 𝟙_ (Over (Sp ℂ)) ⟶ A) : twPt h y = 1 ↔ y = 1 :=
  map_eq_one_iff (MonoidHom.mk' (twPt h) (twPt_mul h)) (twPt_inj h)
def conjLat {g : ℕ} (Λ : Submodule ℤ (Fin g → ℂ)) : Submodule ℤ (Fin g → ℂ) where
  carrier := {z | star z ∈ Λ}
  add_mem' ha hb := by
    show star (_ + _) ∈ Λ
    rw [star_add]; exact Λ.add_mem ha hb
  zero_mem' := by
    show star (0 : Fin g → ℂ) ∈ Λ
    rw [star_zero]; exact Λ.zero_mem
  smul_mem' c z hz := by
    show star (c • z) ∈ Λ
    rw [star_zsmul]; exact Λ.smul_mem c hz
theorem top_le_tw (h : IsGrpPullback A' A cj φ) (y : 𝟙_ (Over (Sp ℂ)) ⟶ A) (U : A'.left.Opens) :
    ⊤ ≤ (twPt h y).left ⁻¹ᵁ U ↔ ⊤ ≤ y.left ⁻¹ᵁ (inv φ ⁻¹ᵁ U) :=
  top_le_invol cj_cj (y.left ≫ inv φ) U
theorem valAt'_tw (h : IsGrpPullback A' A cj φ) (y : 𝟙_ (Over (Sp ℂ)) ⟶ A) (U : A'.left.Opens) (f : Γ(A'.left, U)) :
    valAt' (twPt h y).left U f = star (valAt' y.left (inv φ ⁻¹ᵁ U) (((inv φ).appLE U _ le_rfl).hom f)) :=
  (valAt'_cj (y.left ≫ inv φ) U f).trans (congrArg star (valAt'_comp y.left (inv φ) U f))
theorem top_le_tw_pull (h : IsGrpPullback A' A cj φ) (L : LB A.left) (y : 𝟙_ (Over (Sp ℂ)) ⟶ A) (J : PUnit → L.ι) :
    ⊤ ≤ (twPt h y).left ⁻¹ᵁ (L.pull φ).U J ↔ ⊤ ≤ y.left ⁻¹ᵁ L.U (J PUnit.unit) := by
  refine (top_le_pull L (twPt h y).left φ J).trans ?_
  rw [twPt_comp]
  exact top_le_invol cj_cj y.left _
def conjUnif (h : IsGrpPullback A' A cj φ) {L : LB A.left} {g : ℕ} (u : HolUnif A L g) : HolUnif A' (L.pull φ) g where
  ex z := twPt h (u.ex (star z))
  ex_add z w := by rw [star_add, u.ex_add, twPt_mul]
  ex_onto := (twPt_surj h).comp (u.ex_onto.comp star_involutive.surjective)
  Λ := conjLat u.Λ
  ker z := (twPt_eq_one h _).trans (u.ker _)
  discrete := by
    have := u.discrete
    refine DiscreteTopology.of_continuous_injective (β := u.Λ) (f := fun z => ⟨star z.1, z.2⟩)
      (Continuous.subtype_mk (continuous_star.comp continuous_subtype_val) _) ?_
    intro a b e
    exact Subtype.ext (star_injective (congrArg Subtype.val e))
  full := by
    have k : ∀ w ∈ Submodule.span ℝ (u.Λ : Set (Fin g → ℂ)),
        star w ∈ Submodule.span ℝ (conjLat u.Λ : Set (Fin g → ℂ)) := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span (show star (star x) ∈ u.Λ by rw [star_star]; exact hx)
      | zero => rw [star_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [star_add]; exact Submodule.add_mem _ hx hy
      | smul a x _ hx => rw [star_smul, star_trivial a]; exact Submodule.smul_mem _ _ hx
    refine eq_top_iff.2 fun z _ => ?_
    have := k (star z) (by rw [u.full]; trivial)
    rwa [star_star] at this
  hol U f := by
    obtain ⟨h₁, h₂⟩ := u.hol (inv φ ⁻¹ᵁ U) (((inv φ).appLE U _ le_rfl).hom f)
    simp only [top_le_tw, valAt'_tw]
    exact ⟨h₁.preimage continuous_star, diffOn_star h₁ h₂⟩
  fr J z := star (u.fr (J PUnit.unit) (star z))
  fr_hol J := by
    exact (diffOn_star (u.hol _ 0).1 (u.fr_hol (J PUnit.unit))).mono
      fun z hz => (top_le_tw_pull h L _ J).1 hz
  fr_ne J z hz := star_ne_zero.2 (u.fr_ne _ _ ((top_le_tw_pull h L _ J).1 hz))
  fr_compat I J z hz := by
    have hI := (top_le_tw_pull h L _ I).1 (fun t ht => (hz ht).1)
    have hJ := (top_le_tw_pull h L _ J).1 (fun t ht => (hz ht).2)
    rw [u.fr_compat _ (J PUnit.unit) (star z) (fun t ht => ⟨hI ht, hJ ht⟩), star_mul']
    congr 1
    refine Eq.symm ((valAt'_pull_g L _ φ I J hz).trans ?_)
    rw [twPt_comp]
    exact valAt'_cj _ _ _
def twVec (h : IsGrpPullback A' A cj φ) (v : epsR ℂ ⟶ A) : epsR ℂ ⟶ A' :=
  Over.homMk (dj ≫ v.left ≫ inv φ) (by
    have e : v.left ≫ A.hom = spMap (algebraMap ℂ (DualNumber ℂ)) := Over.w v
    show (dj ≫ v.left ≫ inv φ) ≫ A'.hom = spMap (algebraMap ℂ (DualNumber ℂ))
    rw [Category.assoc, Category.assoc, inv_hom h, reassoc_of% e, reassoc_of% dj_eps, cj_cj, Category.comp_id])
end Conj
end PositivityTheory.Xgn.HodgeGramConjugation
end


