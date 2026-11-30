-- Prove2me | Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsChartOfIsLocalRing
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_ExistsChartOfIsLocalRing
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T15:05:12.744828+00:00
-- url     : https://prove2.me/theorems/4064d326-8059-588c-8eb3-9bf7a77dbef0
-- title:
--   Exists Chart Of Is Local Ring
-- statement:
--   Definitions and structural lemmas for Exists Chart Of Is Local Ring, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsChartOfIsLocalRing.lean

import Mathlib
import Definitions.hex_b6.hex_72.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_MatrixTwoByTwoCongr
import Definitions.hex_62.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeG
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_4d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFiniteMchartCover
import Definitions.hex_31.hex_36.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NonemptyLift
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c3.hex_0b.Thm_Formalism_L2_Pj_dualMap_comp_alg
import Theorems.hex_1e.hex_1a.Thm_Formalism_L2_Pj_dualMap_comp_epsMul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_62.Thm_GlobalTheory_ModelChart_res_mem_secOn
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_36.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieComb_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_28.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_projProper
import Theorems.hex_1d.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabPull
import Theorems.hex_90.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_cubePull
import Theorems.hex_f6.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_isLieComb_iff
import Theorems.hex_8a.hex_fe.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_isTangent_iff
import Theorems.hex_98.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_push_surj
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FlagMod
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
attribute [local instance] Over.cartesianMonoidalCategory
section Ev
variable {Z Z' : Scheme.{0}} {S S' : Type} [CommRing S] [CommRing S']
def ev (z : Sp S ⟶ Z) (U : Z.Opens) (h : ⊤ ≤ z ⁻¹ᵁ U) : Γ(Z, U) →+* S :=
  (z.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).hom).hom
theorem ev_appLE (z : Sp S ⟶ Z') (π : Z' ⟶ Z) {U : Z.Opens} {V : Z'.Opens} (e : V ≤ π ⁻¹ᵁ U)
    (h : ⊤ ≤ z ⁻¹ᵁ V) (h' : ⊤ ≤ (z ≫ π) ⁻¹ᵁ U) (a : Γ(Z, U)) :
    ev z V h ((π.appLE U V e).hom a) = ev (z ≫ π) U h' a := by
  unfold ev
  rw [← Scheme.Hom.appLE_comp_appLE z π U V ⊤ e h]
  rfl
theorem ev_res (z : Sp S ⟶ Z) {U V : Z.Opens} (e : V ≤ U) (h : ⊤ ≤ z ⁻¹ᵁ V) (h' : ⊤ ≤ z ⁻¹ᵁ U) (a : Γ(Z, U)) :
    ev z V h (resG Z e a) = ev z U h' a := by
  unfold ev
  rw [← Scheme.Hom.map_appLE z h (homOfLE e).op]
  rfl
theorem le_preimage_map {T : Scheme.{0}} {z : T ⟶ Z'} (π : Z' ⟶ Z) {U : Z.Opens} {V : Z'.Opens} (e : V ≤ π ⁻¹ᵁ U)
    (h : ⊤ ≤ z ⁻¹ᵁ V) : ⊤ ≤ (z ≫ π) ⁻¹ᵁ U := fun x hx => e (h hx)
theorem le_preimage_mono {T : Scheme.{0}} {z : T ⟶ Z} {U V : Z.Opens} (e : V ≤ U)
    (h : ⊤ ≤ z ⁻¹ᵁ V) : ⊤ ≤ z ⁻¹ᵁ U := fun _ hx => e (h hx)
theorem spMap_ev (z : Sp S ⟶ Z) {U : Z.Opens} (hU : IsAffineOpen U) (h : ⊤ ≤ z ⁻¹ᵁ U) :
    spMap (ev z U h) ≫ hU.fromSpec = z := by
  have h1 := IsAffineOpen.SpecMap_appLE_fromSpec z hU (isAffineOpen_top (Sp S)) h
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at h1
  show Spec.map (z.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).hom) ≫ hU.fromSpec = z
  rw [Spec.map_comp, Category.assoc, h1, ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id,
    Category.id_comp]
def tau {U : Z.Opens} (hU : IsAffineOpen U) : Sp Γ(Z, U) ⟶ Z := hU.fromSpec
theorem tau_le {U V : Z.Opens} (hU : IsAffineOpen U) (e : U ≤ V) : ⊤ ≤ tau hU ⁻¹ᵁ V :=
  fun x _ => e (hU.range_fromSpec.le ⟨x, rfl⟩)
theorem ev_tau_self {U : Z.Opens} (hU : IsAffineOpen U) (h : ⊤ ≤ tau hU ⁻¹ᵁ U) : ev (tau hU) U h = RingHom.id _ := by
  have h1 := spMap_ev (tau hU) hU h
  have h2 : spMap (ev (tau hU) U h) = spMap (RingHom.id _) := by
    rw [← cancel_mono hU.fromSpec, h1]
    exact ((Category.id_comp _).symm.trans (congrArg (· ≫ hU.fromSpec) (Spec.map_id _).symm))
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h2)
theorem ev_tau {U V : Z.Opens} (hU : IsAffineOpen U) (e : U ≤ V) (h : ⊤ ≤ tau hU ⁻¹ᵁ V) (a : Γ(Z, V)) :
    ev (tau hU) V h a = resG Z e a := by
  rw [← ev_res (tau hU) e (tau_le hU le_rfl) h, ev_tau_self]
  rfl
theorem ext_ev_loc {V : Z.Opens} {a b : Γ(Z, V)}
    (h : ∀ p ∈ V, ∃ N : Z.Opens, p ∈ N ∧ ∀ (S : Type) [CommRing S] (z : Sp S ⟶ Z) (hz : ⊤ ≤ z ⁻¹ᵁ V),
      ⊤ ≤ z ⁻¹ᵁ N → ev z V hz a = ev z V hz b) : a = b := by
  apply TopCat.Presheaf.section_ext Z.sheaf V
  intro p hp
  obtain ⟨N, hN, e⟩ := h p hp
  obtain ⟨_, ⟨W, hW, rfl⟩, hpW, hle⟩ := Z.isBasis_affineOpens.exists_subset_of_mem_open
    (show p ∈ ((V ⊓ N : Z.Opens) : Set Z) from ⟨hp, hN⟩) (V ⊓ N).isOpen
  have hWV : W ≤ V := fun q hq => (hle hq).1
  have e0 := e _ (tau hW) (tau_le hW hWV) (tau_le hW fun q hq => (hle hq).2)
  rw [ev_tau hW hWV, ev_tau hW hWV] at e0
  have e1 := Z.presheaf.germ_res_apply (homOfLE hWV) p hpW a
  have e2 := Z.presheaf.germ_res_apply (homOfLE hWV) p hpW b
  exact e1.symm.trans ((congrArg _ e0).trans e2)
theorem ext_ev {V : Z.Opens} {a b : Γ(Z, V)}
    (h : ∀ (S : Type) [CommRing S] (z : Sp S ⟶ Z) (hz : ⊤ ≤ z ⁻¹ᵁ V), ev z V hz a = ev z V hz b) : a = b :=
  ext_ev_loc fun _ hp => ⟨V, hp, fun S _ z hz _ => h S z hz⟩
end Ev
section Pull
variable {X0 : Scheme.{0}} {G : Over X0} [GrpObj G] [IsCommMonObj G] {S S' : Type} [CommRing S] [CommRing S']
def epsHom (φ : S →+* S') {x : Sp S ⟶ X0} {x' : Sp S' ⟶ X0} (h : spMap φ ≫ x = x') :
    overAt x' (DualNumber S') ⟶ overAt x (DualNumber S) :=
  Over.homMk (spMap (dualMap φ)) (by
    show spMap (dualMap φ) ≫ spMap (algebraMap S (DualNumber S)) ≫ x = spMap (algebraMap S' (DualNumber S')) ≫ x'
    rw [← h, ← Category.assoc, ← Category.assoc, spMap_comp', spMap_comp', dualMap_comp_alg])
omit [IsCommMonObj G] in
theorem smT_epsHom (φ : S →+* S') {x : Sp S ⟶ X0} {x' : Sp S' ⟶ X0} (h : spMap φ ≫ x = x') (a : S)
    (v : overAt x (DualNumber S) ⟶ G) : smT x' (φ a) (epsHom φ h ≫ v) = epsHom φ h ≫ smT x a v := by
  apply Over.OverMorphism.ext
  show spMap (epsMul (φ a)) ≫ spMap (dualMap φ) ≫ v.left = spMap (dualMap φ) ≫ spMap (epsMul a) ≫ v.left
  rw [← Category.assoc, ← Category.assoc, spMap_comp', spMap_comp', dualMap_comp_epsMul]
def tanPull (φ : S →+* S') {x : Sp S ⟶ X0} {x' : Sp S' ⟶ X0} (h : spMap φ ≫ x = x') :
    TanM x G →ₛₗ[φ] TanM x' G where
  toFun v := mkT (epsHom φ h ≫ tv v) (by
    rw [← map_zero φ, smT_epsHom, tv_mem, MonObj.comp_one])
  map_add' u v := tanM_ext (MonObj.comp_mul _ _ _)
  map_smul' a v := tanM_ext (smT_epsHom φ h a (tv v)).symm
theorem tv_sum' {x : Sp S ⟶ X0} {κ : Type} (s : Finset κ) (f : κ → TanM x G) :
    tv (∑ i ∈ s, f i) = ∏ i ∈ s, tv (f i) := by
  simp only [tv, toMul_sum, Subgroup.val_finsetProd]
end Pull
section Basis
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
variable {S S' : Type} [CommRing S] [CommRing S']
theorem exists_lieBasis (M : MChart Y) (x : Sp S ⟶ Y.X) (h : ⊤ ≤ x ⁻¹ᵁ M.U) :
    ∃ b : Module.Basis (Fin M.n) S (TanM x Y.t.G),
      (∀ j, (tv (b j)).left = spMap (dualMap (ev x M.U h)) ≫ M.v₀ j) ∧
      ∀ a j, actR Y.t.act a (b j) = ∑ i, ev x M.U h (M.ρ a i j) • b i := by
  have key : ∀ (f : Γ(Y.X, M.U) →+* S) (x : Sp S ⟶ Y.X), spMap f ≫ M.hU.fromSpec = x →
      ∃ b : Module.Basis (Fin M.n) S (TanM x Y.t.G), (∀ j, (tv (b j)).left = spMap (dualMap f) ≫ M.v₀ j) ∧
      ∀ a j, actR Y.t.act a (b j) = ∑ i, f (M.ρ a i j) • b i := by
    rintro f _ rfl
    have hp : ∃ t' : SAB H (Sp S), Nonempty (SABMap t' Y.t (spMap f ≫ M.hU.fromSpec)) := by
      obtain ⟨PP', cub, sym, adj, prim, m, -⟩ :=
        sabPull ReciprocityTheory.ChartRestriction.G.Out.CubePf.cubePull (spMap f ≫ M.hU.fromSpec) Y.t
      exact ⟨_, ⟨m⟩⟩
    obtain ⟨t', ⟨m⟩⟩ := hp
    obtain ⟨v', hv', hb, hact⟩ := M.lie S f _ m
    let u : Fin M.n → TanM (spMap f ≫ M.hU.fromSpec) Y.t.G := fun j =>
      mkT (pushHom m.cart (epsR S) (v' j)) ((PullbackSections.isTangent_iff m.cart _).1 (hb.1 j))
    have hcomb : ∀ (a : Fin M.n → S) (w : epsR S ⟶ t'.G), IsLieComb a v' w ↔
        pushHom m.cart (epsR S) w = tv (∑ i, a i • u i) := fun a w => by
      rw [PullbackSections.isLieComb_iff m.cart, tv_sum']
      rfl
    have hbij : Function.Bijective (Fintype.linearCombination S u) := by
      rw [Function.bijective_iff_existsUnique]
      intro W
      obtain ⟨p, hp⟩ := PullbackSections.push_surj m.cart (tv W)
      have ht : IsTangent p := (PullbackSections.isTangent_iff m.cart p).2 (by rw [hp]; exact tv_mem W)
      refine (existsUnique_congr fun a => ?_).1 (hb.2 p ht)
      rw [hcomb, hp, Fintype.linearCombination_apply]
      exact ⟨fun e => (tanM_ext e).symm, fun e => by rw [e]⟩
    let e := LinearEquiv.ofBijective _ hbij
    have he : ∀ j, (Pi.basisFun S (Fin M.n)).map e j = u j := fun j => by
      simp [e, Fintype.linearCombination_apply_single]
    refine ⟨(Pi.basisFun S (Fin M.n)).map e, fun j => by rw [he]; exact hv' j, fun a j => ?_⟩
    simp only [he]
    apply tanM_ext
    rw [← (hcomb _ _).1 (hact a j)]
    apply Over.OverMorphism.ext
    show ((v' j).left ≫ m.φ) ≫ (Y.t.act.act a).left = ((v' j).left ≫ _) ≫ m.φ
    rw [Category.assoc, Category.assoc, m.act]
  exact key _ x (spMap_ev x M.hU h)
def lieBasis (M : MChart Y) (x : Sp S ⟶ Y.X) (h : ⊤ ≤ x ⁻¹ᵁ M.U) : Module.Basis (Fin M.n) S (TanM x Y.t.G) :=
  (exists_lieBasis M x h).choose
def vec (M : MChart Y) (x : Sp S ⟶ Y.X) (h : ⊤ ≤ x ⁻¹ᵁ M.U) : (Fin M.n → S) ≃ₗ[S] TanM x Y.t.G :=
  (lieBasis M x h).equivFun.symm
theorem isAffineOpen_inf (M M' : MChart Y) : IsAffineOpen (M.U ⊓ M'.U) := by
  have := projProper _ _ _ Y.proj
  have : Y.X.IsSeparated := ⟨by
    rw [← terminal.comp_from Y.s]
    infer_instance⟩
  exact M.hU.inf M'.hU
def chg (M M' : MChart Y) : Matrix (Fin M.n) (Fin M'.n) Γ(Y.X, M.U ⊓ M'.U) :=
  (lieBasis M (tau (isAffineOpen_inf M M')) (tau_le _ inf_le_left)).toMatrix
    (lieBasis M' (tau (isAffineOpen_inf M M')) (tau_le _ inf_le_right))
end Basis
section Det
variable {R R' : Type} [CommRing R] [CommRing R']
def rdet {n n' : ℕ} (A : Matrix (Fin n) (Fin n') R) : R :=
  if h : n = n' then (A.submatrix id (Fin.cast h)).det else 1
theorem rdet_self {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : rdet A = A.det := by
  rw [rdet, dif_pos rfl]; rfl
variable {N : Type} [AddCommGroup N] [Module R N]
theorem rdet_toMatrix_mul {n₁ n₂ n₃ : ℕ} (b₁ : Module.Basis (Fin n₁) R N) (b₂ : Module.Basis (Fin n₂) R N)
    (b₃ : Module.Basis (Fin n₃) R N) :
    rdet (b₁.toMatrix b₂) * rdet (b₂.toMatrix b₃) = rdet (b₁.toMatrix b₃) := by
  nontriviality R
  obtain rfl : n₁ = n₂ := by simpa using Fintype.card_congr (b₁.indexEquiv b₂)
  obtain rfl : n₁ = n₃ := by simpa using Fintype.card_congr (b₁.indexEquiv b₃)
  rw [rdet_self, rdet_self, rdet_self, ← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix]
theorem isUnit_rdet_toMatrix {n₁ n₂ : ℕ} (b₁ : Module.Basis (Fin n₁) R N) (b₂ : Module.Basis (Fin n₂) R N) :
    IsUnit (rdet (b₁.toMatrix b₂)) := by
  have h := rdet_toMatrix_mul b₁ b₂ b₁
  rw [Module.Basis.toMatrix_self, rdet_self, Matrix.det_one] at h
  exact IsUnit.of_mul_eq_one _ h
end Det
section Lines
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
variable {S : Type} [CommRing S]
def detChg (M M' : MChart Y) : Γ(Y.X, M.U ⊓ M'.U)ˣ := (isUnit_rdet_toMatrix
  (lieBasis M (tau (isAffineOpen_inf M M')) (tau_le _ inf_le_left))
  (lieBasis M' (tau (isAffineOpen_inf M M')) (tau_le _ inf_le_right))).unit
structure GChart (Y : Model Xo c β) extends MChart Y where
  gen : ∀ (W : Y.X.Opens) (hW : W ≤ U), ∀ s ∈ secOn Y.t.PP.L (Y.t.G.hom ⁻¹ᵁ W), ∃! a : Γ(Y.X, W), ∀ i,
    s i = (Y.t.G.hom.appLE W (Y.t.G.hom ⁻¹ᵁ W ⊓ Y.t.PP.L.U i) inf_le_left).hom a *
      resG Y.t.G.left (inf_le_inf_right _ (Y.t.G.hom.preimage_mono hW)) (θ i)
def thRat (M M' : GChart Y) : Γ(Y.X, M.U ⊓ M'.U) :=
  (M.gen _ inf_le_left _
    (GlobalTheory.ModelChart.res_mem_secOn _ (Y.t.G.hom.preimage_mono inf_le_right) M'.θ_mem)).exists.choose
theorem ev_thRat (M M' : GChart Y) (g : Sp S ⟶ Y.t.G.left) (i : Y.t.PP.L.ι)
    (h : ⊤ ≤ g ⁻¹ᵁ (Y.t.G.hom ⁻¹ᵁ M.U ⊓ Y.t.PP.L.U i)) (h' : ⊤ ≤ g ⁻¹ᵁ (Y.t.G.hom ⁻¹ᵁ M'.U ⊓ Y.t.PP.L.U i))
    (hh : ⊤ ≤ (g ≫ Y.t.G.hom) ⁻¹ᵁ (M.U ⊓ M'.U)) :
    ev g _ h' (M'.θ i) = ev (g ≫ Y.t.G.hom) _ hh (thRat M M') * ev g _ h (M.θ i) := by
  have hg : ⊤ ≤ g ⁻¹ᵁ (Y.t.G.hom ⁻¹ᵁ (M.U ⊓ M'.U) ⊓ Y.t.PP.L.U i) := fun p hp => ⟨⟨(h hp).1, (h' hp).1⟩, (h hp).2⟩
  have e := congrArg (ev g _ hg) ((M.gen _ inf_le_left _
    (GlobalTheory.ModelChart.res_mem_secOn _ (Y.t.G.hom.preimage_mono inf_le_right) M'.θ_mem)).exists.choose_spec i)
  rw [map_mul, ev_res g _ hg h', ev_res g _ hg h, ev_appLE g _ _ hg hh] at e
  exact e
theorem thRat_unique (M M' : GChart Y) {W : Y.X.Opens} (hW : W ≤ M.U) (hW' : W ≤ M'.U) {a b : Γ(Y.X, W)}
    (H : ∀ e ∈ ({a, b} : Set Γ(Y.X, W)), ∀ (S : Type) [CommRing S] (g : Sp S ⟶ Y.t.G.left) (i : Y.t.PP.L.ι)
      (h : ⊤ ≤ g ⁻¹ᵁ (Y.t.G.hom ⁻¹ᵁ M.U ⊓ Y.t.PP.L.U i)) (h' : ⊤ ≤ g ⁻¹ᵁ (Y.t.G.hom ⁻¹ᵁ M'.U ⊓ Y.t.PP.L.U i))
      (hh : ⊤ ≤ (g ≫ Y.t.G.hom) ⁻¹ᵁ W), ev g _ h' (M'.θ i) = ev (g ≫ Y.t.G.hom) _ hh e * ev g _ h (M.θ i)) :
    a = b := by
  have key : ∀ e ∈ ({a, b} : Set Γ(Y.X, W)), ∀ i,
      resG Y.t.G.left (inf_le_inf_right _ (Y.t.G.hom.preimage_mono hW')) (M'.θ i) =
      (Y.t.G.hom.appLE W (Y.t.G.hom ⁻¹ᵁ W ⊓ Y.t.PP.L.U i) inf_le_left).hom e *
        resG Y.t.G.left (inf_le_inf_right _ (Y.t.G.hom.preimage_mono hW)) (M.θ i) := fun e he i =>
    ext_ev fun S _ g hg => by
      have h := le_preimage_mono (inf_le_inf_right _ (Y.t.G.hom.preimage_mono hW)) hg
      have h' := le_preimage_mono (inf_le_inf_right _ (Y.t.G.hom.preimage_mono hW')) hg
      have hh := le_preimage_map Y.t.G.hom inf_le_left hg
      rw [map_mul, ev_res g _ hg h', ev_res g _ hg h, ev_appLE g _ _ hg hh]
      exact H e he S g i h h' hh
  exact (M.gen W hW _ (GlobalTheory.ModelChart.res_mem_secOn _ (Y.t.G.hom.preimage_mono hW') M'.θ_mem)).unique
    (key a (by simp)) (key b (by simp))
theorem thRat_mul (M M' M'' : GChart Y) {W : Y.X.Opens} (h₁ : W ≤ M.U ⊓ M'.U) (h₂ : W ≤ M'.U ⊓ M''.U)
    (h₃ : W ≤ M.U ⊓ M''.U) :
    resG _ h₁ (thRat M M') * resG _ h₂ (thRat M' M'') = resG _ h₃ (thRat M M'') := by
  refine thRat_unique M M'' (h₁.trans inf_le_left) (h₂.trans inf_le_right) ?_
  intro e he S _ g i h h'' hh
  have h' : ⊤ ≤ g ⁻¹ᵁ (Y.t.G.hom ⁻¹ᵁ M'.U ⊓ Y.t.PP.L.U i) := fun p hp => ⟨(h₁ (hh hp)).2, (h hp).2⟩
  rcases he with rfl | rfl
  · rw [map_mul, ev_res _ h₁ hh (le_preimage_mono h₁ hh), ev_res _ h₂ hh (le_preimage_mono h₂ hh),
      ev_thRat M' M'' g i h' h'' (le_preimage_mono h₂ hh), ev_thRat M M' g i h h' (le_preimage_mono h₁ hh)]
    ring
  · rw [ev_res _ h₃ hh (le_preimage_mono h₃ hh), ev_thRat M M'' g i h h'' (le_preimage_mono h₃ hh)]
theorem thRat_self (M : GChart Y) : thRat M M = 1 := by
  refine thRat_unique M M inf_le_left inf_le_left ?_
  intro e he S _ g i h h' hh
  rcases he with rfl | rfl
  · exact ev_thRat M M g i h h' hh
  · rw [map_one, _root_.one_mul]
theorem isUnit_thRat (M M' : GChart Y) : IsUnit (thRat M M') := by
  have h := thRat_mul M M' M (W := M.U ⊓ M'.U) le_rfl (le_inf inf_le_right inf_le_left) (le_inf inf_le_left inf_le_left)
  rw [thRat_self, map_one] at h
  have e : resG Y.X (le_rfl : M.U ⊓ M'.U ≤ M.U ⊓ M'.U) (thRat M M') = thRat M M' :=
    ext_ev fun _ _ z hz => ev_res z _ hz hz _
  rw [e] at h
  exact IsUnit.of_mul_eq_one _ h
def thUnit (M M' : GChart Y) : Γ(Y.X, M.U ⊓ M'.U)ˣ := (isUnit_thRat M M').unit
variable (Y)
def detLie : LB Y.X := ⟨MChart Y, fun M => M.U, detChg⟩
def detOm : LB Y.X := GlobalTheory.CechPic.dual (detLie Y)
def pushPP : LB Y.X := ⟨GChart Y, fun M => M.U, thUnit⟩
def de : LB Y.X := GlobalTheory.CechPic.dual (pushPP Y)
variable {Y}
end Lines
end GlobalTheory.FlagMod


