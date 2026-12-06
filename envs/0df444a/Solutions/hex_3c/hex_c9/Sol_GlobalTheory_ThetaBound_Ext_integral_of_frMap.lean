-- Prove2me | solution 1 for GlobalTheory.ThetaBound.Ext.integral_of_frMap
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:51:45.059669+00:00
-- url     : https://prove2.me/submissions/02923eca-988f-4ce0-ad72-42049c33d49d

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_27.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointBaseChangeLaws
import Definitions.hex_e9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHom
import Definitions.hex_f8.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ThreeTermComplexOfProjectiveCechModel
import Definitions.hex_ed.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CommonEigenvectorsFlatBaseChange
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_79.hex_17.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNeZeroIff
import Definitions.hex_d7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcFramedPointUniqueAndBaseChange
import Definitions.hex_6c.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_DegenerationDataBaseChangesExistPid
import Definitions.hex_3e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsFramedPointOfArcBaseChange
import Definitions.hex_61.hex_87.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsLetterRingBaseChange
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_da.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LieFreePf
import Definitions.hex_d1.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThetaFramePf
import Definitions.hex_bc.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBridgeA
import Definitions.hex_ee.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_BaseChangeHomTopBijective
import Definitions.hex_df.hex_a7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_DualLiftInjective
import Theorems.hex_d0.hex_cd.Thm_Formalism_L2_Pj_int_val
import Theorems.hex_9c.hex_4d.Thm_GlobalTheory_ArcQ_FrBC_dual_alg
import Theorems.hex_a3.hex_18.Thm_GlobalTheory_ArcQ_FrBC_dual_comp
import Theorems.hex_d5.hex_4b.Thm_GlobalTheory_ArcQ_FrBC_exists_isoMaps_cancel
import Theorems.hex_ff.hex_37.Thm_GlobalTheory_ArcQ_FrBC_gs_of_isoMaps
import Theorems.hex_be.hex_76.Thm_GlobalTheory_ArcQ_FrUniq_tie_iff
import Theorems.hex_85.hex_37.Thm_GlobalTheory_ArcQ_FrUniq_tie_pull
import Theorems.hex_ac.hex_4f.Thm_GlobalTheory_ArcQBC_through_iff
import Theorems.hex_c6.hex_c0.Thm_GlobalTheory_EndDivisible_gs_appLE
import Theorems.hex_57.hex_7c.Thm_GlobalTheory_FramedBaseChange_chart_le
import Theorems.hex_57.hex_c2.Thm_GlobalTheory_FramedBaseChange_spMap_spMap
import Theorems.hex_ad.hex_a2.Thm_GlobalTheory_Reg_ChartInhab_eps_hom
import Theorems.hex_cd.hex_96.Thm_GlobalTheory_Reg_ChartInhab_exists_rigIso
import Theorems.hex_43.hex_51.Thm_GlobalTheory_ThetaBound_Ext_existsUnique_mul_of_isoMaps
import Theorems.hex_1e.hex_a7.Thm_GlobalTheory_ThetaBound_Ext_existsUnique_mul_pull
import Theorems.hex_2f.hex_b7.Thm_GlobalTheory_commonEigenvectors_flat_baseChange
import Theorems.hex_a5.hex_54.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Chart_list_prod_tan__79ee0da3542e
import Theorems.hex_9c.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isTan_dualLift
import Theorems.hex_d5.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pushR_inj
import Theorems.hex_60.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pushR_left
import Theorems.hex_25.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pushR_map
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_3a.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tanBC_alg
import Theorems.hex_81.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tcoord_scale
import Theorems.hex_66.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tcoord_spec
import Theorems.hex_2b.hex_52.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tvec_eig_iff
import Theorems.hex_13.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tvec_inj
import Theorems.hex_3c.hex_a3.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tvec_tmap
import Theorems.hex_e3.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_univChartLoc
import Theorems.hex_14.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_DVR_secOfIso_spec
import Theorems.hex_69.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubCancel
import Theorems.hex_76.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubComp
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_d9.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabCancel
import Theorems.hex_6d.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabComp
import Theorems.hex_1d.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabPull
import Theorems.hex_90.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_cubePull
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
namespace ReciprocityTheory.ChartRestriction.G.Chart
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
variable {n : ℕ} {x : ∀ m : ℕ, sp (R₀ := R) (JetR R (Fin n) m) ⟶ G} (hx : IsUnivChart G n x)
include hx
end ReciprocityTheory.ChartRestriction.G.Chart
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
namespace ReciprocityTheory.ChartRestriction.G.Chart
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
variable {n : ℕ} {x : ∀ m : ℕ, sp (R₀ := R) (JetR R (Fin n) m) ⟶ G} (hx : IsUnivChart G n x)
end ReciprocityTheory.ChartRestriction.G.Chart
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
namespace ReciprocityTheory.ChartRestriction.G.Chart
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R]
variable {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
end ReciprocityTheory.ChartRestriction.G.Chart
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
namespace ReciprocityTheory.ChartRestriction.G.Chart
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
variable {n : ℕ} {x : ∀ m : ℕ, sp (R₀ := R) (JetR R (Fin n) m) ⟶ G} (hx : IsUnivChart G n x)
end ReciprocityTheory.ChartRestriction.G.Chart
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
namespace ReciprocityTheory.ChartRestriction.G.Chart
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
variable {n : ℕ} {x : ∀ m : ℕ, sp (R₀ := R) (JetR R (Fin n) m) ⟶ G} (hx : IsUnivChart G n x)
include hx
end ReciprocityTheory.ChartRestriction.G.Chart
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThetaBound.Ext
section Lie
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.LieRel
open ReciprocityTheory.ChartRestriction.G.Chart (tvec tmap tvec_inj isTan_tvec univChartLoc tanBC_alg
  pushR pushR_left pushR_map tvec_tmap fB dualMapA pushR_inj)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
theorem exists_eigenbasis_pullback {V V' : Type} [CommRing V] [IsLocalRing V] [IsNoetherianRing V] [CommRing V']
    [Algebra V V'] [Module.Flat V V'] (G : Over (Sp V)) [GrpObj G] [Smooth G.hom] {O : Type} (act : O → (G ⟶ G))
    [∀ a, IsMonHom (act a)] (χ : O → V) {m : ℕ} (u : Fin m → (epsOver V V ⟶ G)) (ht : ∀ i, IsTan (u i))
    (he : ∀ i a, (u i ≫ act a).left = spMap (epsMul (χ a)) ≫ (u i).left)
    (hb : ∀ w : epsOver V V ⟶ G, IsTan w → (∀ a, (w ≫ act a).left = spMap (epsMul (χ a)) ≫ w.left) →
      ∃! c : Fin m → V, IsComb u c w) :
    ∃ u' : Fin m → (epsOver V' V' ⟶ (Over.pullback (fB V V')).obj G), (∀ i, IsTan (u' i)) ∧
      (∀ i a, (u' i ≫ (Over.pullback (fB V V')).map (act a)).left =
        spMap (epsMul (algebraMap V V' (χ a))) ≫ (u' i).left) ∧
      (∀ w : epsOver V' V' ⟶ (Over.pullback (fB V V')).obj G, IsTan w →
        (∀ a, (w ≫ (Over.pullback (fB V V')).map (act a)).left = spMap (epsMul (algebraMap V V' (χ a))) ≫ w.left) →
        ∃! c : Fin m → V', IsComb u' c w) ∧
      ∀ i, (u' i).left ≫ pullback.fst G.hom (fB V V') = spMap (dualMap (algebraMap V V')) ≫ (u i).left := by
  have isTan_iff : ∀ {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] (w : epsOver R R ⟶ G),
      ReciprocityTheory.ChartRestriction.G.Chart.IsTan w ↔ IsTan w := by
    intro R _ G _ w
    unfold ReciprocityTheory.ChartRestriction.G.Chart.IsTan IsTan
    constructor
    · intro h
      exact congrArg (fun q => Over.Hom.left q) h
    · intro h
      exact Over.OverMorphism.ext h
  have prod_tvec : ∀ {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] {n : ℕ}
      {x : ∀ k : ℕ, ReciprocityTheory.ChartRestriction.G.Chart.sp (R₀ := R) (ReciprocityTheory.ChartRestriction.G.Chart.JetR R (Fin n) k) ⟶ G}
      (hx : ReciprocityTheory.ChartRestriction.G.Chart.IsUnivChart G n x) {m : ℕ} (c : Fin m → R) (b : Fin m → Fin n → R),
      (List.ofFn fun i => tvec (x := x) (c i • b i)).prod = tvec (x := x) (∑ i, c i • b i) := by
    intro R _ G _ n x hx m c b
    obtain ⟨h, hh⟩ := ReciprocityTheory.ChartRestriction.G.Chart.list_prod_tan' hx (fun i => tvec (x := x) (c i • b i))
      (fun i => isTan_tvec hx _)
    calc (List.ofFn fun i => tvec (x := x) (c i • b i)).prod
        = tvec (x := x) (ReciprocityTheory.ChartRestriction.G.Chart.tcoord hx _ h) := ReciprocityTheory.ChartRestriction.G.Chart.tcoord_spec hx _ h
      _ = tvec (x := x) (∑ i, c i • b i) := by
        rw [hh]
        congr 1
        exact Finset.sum_congr rfl (fun i _ => ReciprocityTheory.ChartRestriction.G.Chart.tcoord_tvec hx _)
  have comb_iff : ∀ {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] {n : ℕ}
      {x : ∀ k : ℕ, ReciprocityTheory.ChartRestriction.G.Chart.sp (R₀ := R) (ReciprocityTheory.ChartRestriction.G.Chart.JetR R (Fin n) k) ⟶ G}
      (hx : ReciprocityTheory.ChartRestriction.G.Chart.IsUnivChart G n x) {m : ℕ} (b : Fin m → Fin n → R) (c : Fin m → R)
      (w : epsOver R R ⟶ G),
      IsComb (fun i => tvec (x := x) (b i)) c w ↔ w = tvec (x := x) (∑ i, c i • b i) := by
    intro R _ G _ n x hx m b c w
    have hs : ∀ i, tvec (x := x) (c i • b i) =
        ReciprocityTheory.ChartRestriction.G.Chart.spMap (ReciprocityTheory.ChartRestriction.G.Chart.scaleD (c i)) ≫ tvec (x := x) (b i) :=
      fun i => ReciprocityTheory.ChartRestriction.G.Chart.tvec_smul hx (c i) (b i)
    constructor
    · rintro ⟨u', hu', rfl⟩
      have e : u' = fun i => tvec (x := x) (c i • b i) := by
        funext i
        apply Over.OverMorphism.ext
        rw [hu' i, hs i]
        rfl
      subst e
      exact prod_tvec hx c b
    · intro hw
      refine ⟨fun i => tvec (x := x) (c i • b i), fun i => ?_, ?_⟩
      · dsimp only
        rw [hs i]
        rfl
      · rw [hw, prod_tvec hx c b]
  have eig_iff : ∀ {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] {n : ℕ}
      {x : ∀ k : ℕ, ReciprocityTheory.ChartRestriction.G.Chart.sp (R₀ := R) (ReciprocityTheory.ChartRestriction.G.Chart.JetR R (Fin n) k) ⟶ G}
      (hx : ReciprocityTheory.ChartRestriction.G.Chart.IsUnivChart G n x) (f : G ⟶ G) [IsMonHom f] (c : Fin n → R) (s : R),
      (tvec (x := x) c ≫ f).left = spMap (epsMul s) ≫ (tvec (x := x) c).left ↔ tmap hx f c = s • c := by
    intro R _ G _ n x hx f _ c s
    rw [← ReciprocityTheory.ChartRestriction.G.Chart.tvec_eig_iff hx f c s]
    constructor
    · intro h
      exact Over.OverMorphism.ext h
    · intro h
      exact congrArg (fun q => Over.Hom.left q) h
  have vecMul_eq : ∀ {A S : Type} [CommRing A] [CommRing S] [Algebra A S] {d : ℕ}
      (L : (Fin d → A) →ₗ[A] (Fin d → A)) (T : (Fin d → S) →ₗ[S] (Fin d → S)),
      (∀ c, T (algebraMap A S ∘ c) = algebraMap A S ∘ L c) → ∀ (w : Fin d → S),
      w ᵥ* (Matrix.of fun i k => L (fun j => if i = j then 1 else 0) k).map (algebraMap A S) = T w := by
    intro A S _ _ _ d L T hT w
    rw [LinearMap.pi_apply_eq_sum_univ T w]
    funext k
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have e : (fun j => if i = j then (1 : S) else 0) = algebraMap A S ∘ (fun j => if i = j then (1 : A) else 0) := by
      funext j
      by_cases h : i = j <;> simp [h]
    rw [e, hT]
    rfl
  obtain ⟨d, x, hx⟩ := univChartLoc G
  obtain ⟨x', hx', hxx'⟩ := tanBC_alg (R' := V') G d x hx
  have htan : ∀ i, ReciprocityTheory.ChartRestriction.G.Chart.IsTan (u i) := fun i => (isTan_iff (u i)).2 (ht i)
  obtain ⟨b, hu⟩ : ∃ b : Fin m → Fin d → V, u = fun i => tvec (x := x) (b i) :=
    ⟨fun i => ReciprocityTheory.ChartRestriction.G.Chart.tcoord hx (u i) (htan i),
      funext fun i => ReciprocityTheory.ChartRestriction.G.Chart.tcoord_spec hx (u i) (htan i)⟩
  subst hu
  have hbe : ∀ i a, tmap hx (act a) (b i) = χ a • b i :=
    fun i a => (eig_iff hx (act a) (b i) (χ a)).1 (he i a)
  let M : O → Matrix (Fin d) (Fin d) V :=
    fun a => Matrix.of fun i k => tmap hx (act a) (fun j => if i = j then 1 else 0) k
  have hMV : ∀ a (w : Fin d → V), w ᵥ* (M a).map (algebraMap V V) = tmap hx (act a) w :=
    fun a w => vecMul_eq (tmap hx (act a)) (tmap hx (act a)) (fun c => by ext; simp) w
  have hM0 : ∀ a (w : Fin d → V), w ᵥ* M a = tmap hx (act a) w := by
    intro a w
    have e : (M a).map (algebraMap V V) = M a := by
      ext i k
      rfl
    rw [← e]
    exact hMV a w
  have key := (GlobalTheory.commonEigenvectors_flat_baseChange V O d m M χ).1 V b
    (fun k a => (hM0 a (b k)).trans (hbe k a))
    (fun w hw => by
      have hw' : ∀ a, tmap hx (act a) w = χ a • w := fun a => (hMV a w).symm.trans (hw a)
      obtain ⟨c, hc, huniq⟩ := hb (tvec (x := x) w) ((isTan_iff _).1 (isTan_tvec hx w))
        (fun a => (eig_iff hx (act a) w (χ a)).2 (hw' a))
      refine ⟨c, ?_, fun c' hc' => huniq c' ?_⟩
      · exact tvec_inj hx ((comb_iff hx b c _).1 hc)
      · exact (comb_iff hx b c' _).2 (congrArg (fun z => tvec (x := x) z) hc'))
  have hT : ∀ a c, tmap hx' ((Over.pullback (fB V V')).map (act a)) (algebraMap V V' ∘ c) =
      algebraMap V V' ∘ tmap hx (act a) c := by
    intro a c
    apply tvec_inj hx'
    rw [tvec_tmap hx' ((Over.pullback (fB V V')).map (act a))]
    apply pushR_inj G
    apply Over.OverMorphism.ext
    rw [pushR_map, Over.comp_left, pushR_left, pushR_left, hxx' c, hxx' (tmap hx (act a) c),
      tvec_tmap hx (act a) c, Over.comp_left, Category.assoc]
  have hbe' : ∀ i a, tmap hx' ((Over.pullback (fB V V')).map (act a)) (algebraMap V V' ∘ b i) =
      algebraMap V V' (χ a) • (algebraMap V V' ∘ b i) := by
    intro i a
    rw [hT, hbe i a]
    funext j
    simp
  refine ⟨fun i => tvec (x := x') (algebraMap V V' ∘ b i), fun i => (isTan_iff _).1 (isTan_tvec hx' _),
    fun i a => (eig_iff hx' _ _ _).2 (hbe' i a), ?_, fun i => hxx' (b i)⟩
  intro w hw hwe
  have hwc := (isTan_iff w).2 hw
  obtain ⟨c', rfl⟩ : ∃ c', w = tvec (x := x') c' := ⟨_, ReciprocityTheory.ChartRestriction.G.Chart.tcoord_spec hx' w hwc⟩
  have hce : ∀ a, tmap hx' ((Over.pullback (fB V V')).map (act a)) c' = algebraMap V V' (χ a) • c' :=
    fun a => (eig_iff hx' _ c' _).1 (hwe a)
  have hk := key V' c' (fun a => (vecMul_eq (tmap hx (act a))
    (tmap hx' ((Over.pullback (fB V V')).map (act a))) (hT a) c').trans (hce a))
  refine (existsUnique_congr fun cf => ?_).2 hk
  rw [comb_iff hx' (fun i => algebraMap V V' ∘ b i) cf]
  constructor
  · intro h
    exact tvec_inj hx' h
  · intro h
    exact congrArg (fun z => tvec (x := x') z) h
end Lie
end GlobalTheory.ThetaBound.Ext
end
end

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
open GlobalTheory GlobalTheory.ThetaBound GlobalTheory.ThetaBound.Ext
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
open GlobalTheory.ArcQ GlobalTheory.Frames GlobalTheory.Reg.ChartInhab GlobalTheory.Reg.LiftUnique
theorem solution (T T' : CDVR) (io : c.F →+* T.Fr) (iT : T.Fr →+* T'.Fr) (φ : T.V →+* T'.V)
    (hφ : ∀ a, algebraMap T'.V T'.Fr (φ a) = iT (algebraMap T.V T.Fr a)) :
    letI := io.toAlgebra
    letI := (iT.comp io).toAlgebra
    ∀ (ψ : T.Fr →ₐ[c.F] T'.Fr) (y : FrPt Xo c T.Fr) (y' : FrPt Xo c T'.Fr), ψ.toRingHom = iT → FrMap ψ y y' →
      Integral T io y → Integral T' (iT.comp io) y' := by
  intro ψ y y' hψ hm hy
  letI : Algebra c.F T.Fr := io.toAlgebra
  letI : Algebra c.F T'.Fr := (iT.comp io).toAlgebra
  have isoSec : ∀ {X Y : Scheme.{0}} {L : LB X} {L' : LB Y} {F : Y ⟶ X} (w : LB.Iso L' (L.pull F))
      (hw : w.IsGen) (hA : L'.IsLB) (hB : (L.pull F).IsLB) (s : LB.Sec (L.pull F)),
      IsoMaps w (ReciprocityTheory.ChartRestriction.G.DVR.secOfIso s hw hA hB) s := by
    intro X Y L L' F w hw hA hB s i k
    have e := ReciprocityTheory.ChartRestriction.G.DVR.secOfIso_spec s hw hA hB k i
    have hV : (L.pull F).U i ⊓ L'.U k ≤ L'.U k ⊓ (L.pull F).U i := le_of_eq (inf_comm _ _)
    have e2 := congrArg (ReciprocityTheory.ChartRestriction.G.DVR.rs hV) e
    unfold ReciprocityTheory.ChartRestriction.G.DVR.isoCand at e2
    unfold ReciprocityTheory.ChartRestriction.G.Semi.res at e2
    unfold ReciprocityTheory.ChartRestriction.G.DVR.rs at e2
    have hcomp : ∀ {U V W : Y.Opens} (h1 : V ≤ U) (h2 : W ≤ V) (a : Γ(Y, U)),
        (Y.presheaf.map (homOfLE h2).op).hom ((Y.presheaf.map (homOfLE h1).op).hom a) =
          (Y.presheaf.map (homOfLE (h2.trans h1)).op).hom a := by
      intro U V W h1 h2 a
      change (Y.presheaf.map (homOfLE h1).op ≫ Y.presheaf.map (homOfLE h2).op).hom a = _
      rw [← Functor.map_comp]
      rfl
    have hid : ∀ {U : Y.Opens} (h : U ≤ U) (a : Γ(Y, U)), (Y.presheaf.map (homOfLE h).op).hom a = a := by
      intro U h a
      change (Y.presheaf.map (𝟙 (Opposite.op U))).hom a = a
      rw [CategoryTheory.Functor.map_id]
      rfl
    simp only [map_mul, Units.coe_map_inv, MonoidHom.coe_coe, hcomp] at e2
    erw [hid] at e2
    rw [e2]
    exact (Units.mul_inv_cancel_left (w.s (i, k)) _).symm
  obtain ⟨G, t', m1, m2, ⟨ub, htan, heig, hbas, hlift⟩, θ, hθ, htie⟩ := hy
  have hsq : (algebraMap T'.V T'.Fr).comp φ = iT.comp (algebraMap T.V T.Fr) := RingHom.ext hφ
  have hsqS : spMap (algebraMap T'.V T'.Fr) ≫ spMap φ = spMap iT ≫ spMap (algebraMap T.V T.Fr) := by
    rw [GlobalTheory.FramedBaseChange.spMap_spMap, GlobalTheory.FramedBaseChange.spMap_spMap, hsq]
  have hcast : ∀ {S' S : Scheme.{0}} {t₁ : SAB H S'} {t₂ : SAB H S} {f g : S' ⟶ S} (h : f = g) (m : SABMap t₁ t₂ f),
      ∃ m' : SABMap t₁ t₂ g, m'.φ = m.φ := by
    intro S' S t₁ t₂ f g h m
    subst h
    exact ⟨m, rfl⟩
  obtain ⟨PP', cub', sym', adj', prim', n2, hn2⟩ := sabPull Out.CubePf.cubePull (spMap φ) G
  let G' := (fun {t : SAB H (Sp T'.V)} (_ : SABMap t G (spMap φ)) => t) n2
  obtain ⟨PP'', cub'', sym'', adj'', prim'', m2', hm2'⟩ :=
    sabPull Out.CubePf.cubePull (spMap (algebraMap T'.V T'.Fr)) G'
  let t'' := (fun {t : SAB H (Sp T'.Fr)} (_ : SABMap t G' (spMap (algebraMap T'.V T'.Fr))) => t) m2'
  obtain ⟨k, hk⟩ := sabComp pullCubComp E H _ _ _ G G' t'' (spMap φ) (spMap (algebraMap T'.V T'.Fr)) n2 m2'
  obtain ⟨k', hk'⟩ := hcast hsqS k
  obtain ⟨n, hn⟩ := sabCancel pullCubCancel E H _ _ _ G t' t'' (spMap (algebraMap T.V T.Fr)) (spMap iT) m2 k'
  have hx' : spMap iT ≫ y.x = y'.x := by rw [hm.1, hψ]
  obtain ⟨m1c, hm1c⟩ := sabComp pullCubComp E H _ _ _ Xo.univ.t t' t'' y.x (spMap iT) m1 n
  obtain ⟨m1', hm1'⟩ := hcast hx' m1c
  have hφinj : Function.Injective φ := by
    intro a b h
    apply IsFractionRing.injective T.V T.Fr
    apply iT.injective
    rw [← hφ, ← hφ, h]
  letI : Algebra T.V T'.V := φ.toAlgebra
  haveI : Module.IsTorsionFree T.V T'.V := ⟨fun r hr a b hab => by
    have hr0 : φ r ≠ 0 := fun h0 => hr.ne_zero (hφinj (by rw [h0, map_zero]))
    exact mul_left_cancel₀ hr0 hab⟩
  haveI : Module.Flat T.V T'.V := inferInstance
  obtain ⟨_, hsm, hsep, hqc, -, -⟩ := G.semi
  have hχ : ∀ (τ : E →+* ℂ) (a : 𝓞 E), ∃ z : T.V, algebraMap T.V T.Fr z = io (embK c τ a) :=
    fun τ a => int_val (c := c) T io τ a
  choose χ hχ using hχ
  haveI : ∀ a, IsMonHom (G.act.act a) := G.act.hom
  have hLie := fun τ => exists_eigenbasis_pullback (V' := T'.V) G.G (fun a => G.act.act a) (χ τ) (ub τ) (htan τ)
    (fun i a => heig τ i a (χ τ a) (hχ τ a))
    (fun w hw he => hbas τ w hw (fun a z hz => by
      have hz' : z = χ τ a := IsFractionRing.injective T.V T.Fr (by rw [hz, hχ])
      rw [hz']
      exact he a))
  choose ub' htan' heig' hbas' hpr' using hLie
  have hpr'' : ∀ τ i, (ub' τ i).left ≫ pullback.fst G.G.hom (spMap φ) = spMap (dualMap φ) ≫ (ub τ i).left :=
    hpr'
  have hmono : Mono (spMap (algebraMap T.V T.Fr)) := by
    haveI : Epi (CommRingCat.ofHom (algebraMap T.V T.Fr)) := IsLocalization.epi (nonZeroDivisors T.V) T.Fr
    exact Scheme.Spec.map_mono (CommRingCat.ofHom (algebraMap T.V T.Fr)).op
  have hlift' : ∀ τ i, ∃ u'' : Sp (DualNumber T'.Fr) ⟶ t''.G.left, u'' ≫ m1'.φ = y'.u τ i ∧
      u'' ≫ m2'.φ = spMap (dualMap (algebraMap T'.V T'.Fr)) ≫ (ub' τ i).left := by
    intro τ i
    obtain ⟨u0, hu1, hu2⟩ := hlift τ i
    have hw : (spMap (dualMap (algebraMap T'.V T'.Fr)) ≫ (ub' τ i).left) ≫ G'.G.hom =
        spMap (algebraMap T'.Fr (DualNumber T'.Fr)) ≫ spMap (algebraMap T'.V T'.Fr) := by
      rw [Category.assoc, Over.w (ub' τ i), GlobalTheory.Reg.ChartInhab.eps_hom, GlobalTheory.ArcQ.FrBC.dual_alg]
    have hb0 : u0 ≫ t'.G.hom = spMap (algebraMap T.Fr (DualNumber T.Fr)) := by
      apply (cancel_mono (spMap (algebraMap T.V T.Fr))).1
      rw [Category.assoc, ← m2.cart.1.w, ← Category.assoc, hu2, Category.assoc, Over.w (ub τ i),
        GlobalTheory.Reg.ChartInhab.eps_hom, GlobalTheory.ArcQ.FrBC.dual_alg]
    have hkey : m2'.cart.1.lift _ _ hw ≫ n.φ = spMap (dualMap iT) ≫ u0 := by
      apply m2.cart.1.hom_ext
      · rw [Category.assoc, ← hn, hk', hk, ← Category.assoc, m2'.cart.1.lift_fst, Category.assoc, hn2,
          hpr'' τ i, Category.assoc, hu2, ← Category.assoc, ← Category.assoc, ← GlobalTheory.ArcQ.FrBC.dual_comp,
          ← GlobalTheory.ArcQ.FrBC.dual_comp, hsq]
      · rw [Category.assoc, n.cart.1.w, ← Category.assoc, m2'.cart.1.lift_snd, Category.assoc, hb0,
          GlobalTheory.ArcQ.FrBC.dual_alg]
    refine ⟨m2'.cart.1.lift _ _ hw, ?_, m2'.cart.1.lift_fst _ _ _⟩
    rw [hm1', hm1c, ← Category.assoc, hkey, Category.assoc, hu1, hm.2.1 τ i, hψ]
  unfold Integral
  refine ⟨G', t'', m1', m2', ⟨ub', htan', fun τ i a z hz => ?_, fun τ w hw he => ?_, hlift'⟩, ?_⟩
  · have hz' : z = φ (χ τ a) := IsFractionRing.injective T'.V T'.Fr (by rw [hz, hφ, hχ]; rfl)
    rw [hz']
    exact heig' τ i a
  · exact hbas' τ w hw (fun a => he a (φ (χ τ a)) (by rw [hφ, hχ]; rfl))
  · obtain ⟨wn, hwn⟩ := GlobalTheory.Reg.ChartInhab.exists_rigIso n2
    letI : GrpObj ((Over.pullback (spMap φ)).obj G.G) := G'.grp
    have hAlb := G'.PP.isLB
    have hBlb := pull_isLB G.PP.isLB n2.φ
    let θ' := ReciprocityTheory.ChartRestriction.G.DVR.secOfIso (thfPull G.PP.L n2.φ θ) hwn.1 hAlb hBlb
    have hiso : IsoMaps wn θ' (thfPull G.PP.L n2.φ θ) := isoSec wn hwn.1 hAlb hBlb _
    have hT : GlobalTheory.ArcQ.FrUniq.Comparison₂ m1 m2 θ y.s := (GlobalTheory.ArcQ.FrUniq.tie_iff m1 m2 θ y.s).1 htie
    obtain ⟨-, -, pm, hps, hpb, hpm⟩ := hm
    have hT' : GlobalTheory.ArcQ.FrUniq.Comparison₂ m1' k' θ y'.s := by
      refine GlobalTheory.ArcQ.FrUniq.tie_pull m1 m2 θ y.s n m1' k' hx'.symm rfl (hm1'.trans hm1c) hn y'.s pm hps
        (by rw [hpb, hψ]) (fun Z r z j hz => ?_) hT
      rw [← hpm (fun _ => j) (GlobalTheory.FramedBaseChange.chart_le pm hps _)]
      exact GlobalTheory.EndDivisible.gs_appLE r pm z _ _ _ hz _
    obtain ⟨w1, wk, σ, hr1, hrk, hsec, hpt⟩ := hT'
    obtain ⟨θk, hθk, hik⟩ := (GlobalTheory.ArcQBC.through_iff (w := wk) θ σ).2
      (fun z j kk hj hk => hpt _ (𝟙 _) z j kk hj hk)
    obtain ⟨w', hw', hi'⟩ := GlobalTheory.ArcQ.FrBC.exists_isoMaps_cancel n2 m2' k' hsqS.symm (hk'.trans hk) hwn hrk
      hiso (fun _ _ => rfl) hik hθk
    refine ⟨θ', ?_, (GlobalTheory.ArcQ.FrUniq.tie_iff m1' m2' θ' y'.s).2 ⟨w1, w', σ, hr1, hw', hsec,
      fun Z r z j kk hj hk => GlobalTheory.ArcQ.FrBC.gs_of_isoMaps hi' (fun _ _ => rfl) r z j kk hj hk⟩⟩
    intro σ''
    haveI : CompactSpace G.G.left := QuasiCompact.compactSpace_of_compactSpace G.G.hom
    have hgen := existsUnique_mul_pull (f := G.G.hom) (f' := G'.G.hom) (π := n2.φ) G.PP.isLB n2.cart.1 θ
      (fun σ => hθ σ)
    exact existsUnique_mul_of_isoMaps (f' := G'.G.hom) G.PP.isLB hAlb hwn.1 θ' _ hiso hgen σ''
