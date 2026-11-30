-- Prove2me | Definitions.hex_60.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PullQkSurjective
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PullQkSurjective
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T10:50:08.921681+00:00
-- url     : https://prove2.me/theorems/60da98ae-e261-5e9a-9071-098d1747f540
-- title:
--   Pull Qk Surjective
-- statement:
--   Definitions and structural lemmas for Pull Qk Surjective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PullQkSurjective.lean

import Mathlib
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Theorems.hex_df.hex_6e.Thm_GlobalTheory_ArcPull_cPoint_proj
import Theorems.hex_dd.hex_ae.Thm_GlobalTheory_ArcPull_pmaps_om
import Theorems.hex_e0.hex_16.Thm_GlobalTheory_ArcPull_tau_val
import Theorems.hex_23.hex_4e.Thm_GlobalTheory_ArcTransport_GtRel_isAdd
import Theorems.hex_3a.hex_08.Thm_GlobalTheory_ArcTransport_base_comm
import Theorems.hex_b5.hex_62.Thm_GlobalTheory_ArcTransport_exists_gtRel
import Theorems.hex_1f.hex_23.Thm_GlobalTheory_ArcTransport_gtRel_iff
import Theorems.hex_43.hex_2b.Thm_GlobalTheory_ArcTransport_pushF_injective
import Theorems.hex_55.hex_5e.Thm_GlobalTheory_ArcTransport_tau_val
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_87.hex_61.Thm_GlobalTheory_TorusExt_iota_b
import Theorems.hex_3b.hex_2c.Thm_GlobalTheory_TorusExt_iota_val
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_32.hex_90.Thm_P2M_GlobalTheory_ArcTransport_exists_good__b067f9275064
import Theorems.hex_d1.hex_bb.Thm_P2M_GlobalTheory_ArcTransport_gt__push_64b33aecfb9b
import Theorems.hex_d1.hex_e3.Thm_P2M_GlobalTheory_DegPull_exists_good__8835be56d0ec
import Theorems.hex_45.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_4f.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_maps_iff
import Theorems.hex_09.hex_4a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_maps_of_good
import Theorems.hex_52.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_gt
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ArcPull
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
open GlobalTheory.TorusExt
attribute [local instance] gtGroup
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} (hD : IsPullDeg φ D D') {F : Type} [Field F] [Algebra (FractionRing R) F]
  [Algebra (FractionRing R') F]
def Compat (φ : R →+* R') (F : Type) [Field F] [Algebra (FractionRing R) F] [Algebra (FractionRing R') F] : Prop :=
  ∀ r : R, algebraMap (FractionRing R) F (algebraMap R (FractionRing R) r) =
    algebraMap (FractionRing R') F (algebraMap R' (FractionRing R') (φ r))
theorem Compat.base (hF : Compat φ F) : (TF (R := R') F).hom ≫ spMap φ = (TF (R := R) F).hom :=
  ArcTransport.base_comm hF
theorem Compat.sq (hF : Compat φ F) : jFK (R := R') F ≫ jK R' ≫ spMap φ = jFK (R := R) F ≫ jK R :=
  (Category.assoc _ _ _).symm.trans hF.base
theorem c_symm (y : D.X) : (D'.c (hD.xe.symm y)).left ≫ proj hD = spMap φ ≫ (D.c y).left := by
  have := hD.c_pr (hD.xe.symm y)
  rwa [AddEquiv.apply_symm_apply] at this
theorem pullGt_val {g : GtPtF D F} {g' : GtPtF D' F} (h : IsPullGtF φ hD F g g') (χ : D'.X) {Z : Scheme.{0}}
    (r : Z ⟶ Sp F) {z : Z} {J J'} (hJ : Good D.P.L z J) (hJ' : Good D'.P.L z J') :
    val (g.s (hD.xe χ)) r z J = (om hD.w z J J' (r ≫ (cP D' _ χ * g'.b).left))⁻¹ *
      om hD.w z J J' (r ≫ (cP D' (TF (R := R') F) χ).left) * om hD.w z J J' (r ≫ g'.b.left) *
      (om hD.w z J J' (r ≫ (1 : TF (R := R') F ⟶ D'.P.A).left))⁻¹ * val (g'.s χ) r z J' := by
  obtain ⟨hψ, hm⟩ := h.2 χ
  have pm := (maps_iff hD.w _ _ _ (g'.s χ) (g.s (hD.xe χ)) (𝟙 _) _
    (GeneratorPullback.pullAlong_le _ _ _ _ _ hψ) (fun _ => rfl)).1 hm
  have e := pmaps_om hψ pm r z hJ hJ'
  exact (congrArg (fun q => val (g.s (hD.xe χ)) q z J) (Category.comp_id r).symm).trans <| e.trans (congrArg₂ (· * ·) (prod_gt g'.b χ (fun q => om hD.w z J J' (r ≫ q))) rfl)
theorem isPullGtF_of_val (hF : Compat φ F) {g : GtPtF D F} {g' : GtPtF D' F} (hb : g'.b.left ≫ proj hD = g.b.left)
    (h : ∀ χ (y : Sp F) J J', Good D.P.L y J → Good D'.P.L y J' →
      vS (g.s (hD.xe χ)) y J = (om hD.w y J J' (cP D' _ χ * g'.b).left)⁻¹ *
      om hD.w y J J' (cP D' (TF (R := R') F) χ).left * om hD.w y J J' g'.b.left *
      (om hD.w y J J' (1 : TF (R := R') F ⟶ D'.P.A).left)⁻¹ * vS (g'.s χ) y J') : IsPullGtF φ hD F g g' := by
  refine ⟨hb, fun χ => ?_⟩
  have hb' : ArcTransport.pushF (pull_grp hD) hF.base g'.b = g.b := Over.OverMorphism.ext hb
  have hψ : ∀ i, DegPre.gtφ D' F g'.b χ i ≫ proj hD = 𝟙 _ ≫ DegPre.gtφ D F g.b (hD.xe χ) i := fun i => by
    have := ArcTransport.gtφ_push (pull_grp hD) hF.base (c_symm hD) g'.b (hD.xe χ) i
    rw [AddEquiv.symm_apply_apply, hb'] at this
    exact this.trans (Category.id_comp _).symm
  exact ⟨hψ, maps_of_good ((isGen_iff _).1 hD.w_gen) D.P.isLB D'.P.isLB _ (g'.isGen χ) _ (g.isGen _) hψ
    fun y J J' hJ hJ' => (h χ y J J' hJ hJ').trans (congrArg₂ (· * ·)
      (prod_gt g'.b χ (fun r => om hD.w y J J' r)).symm rfl)⟩
theorem isPullGtF_iff (hF : Compat φ F) (g : GtPtF D F) (g' : GtPtF D' F) :
    IsPullGtF φ hD F g g' ↔ ArcTransport.GtRel hD.w hD.xe.symm (fun _ => 1) g g' := by
  rw [ArcTransport.gtRel_iff (pull_grp hD) hF.base (c_symm hD) ((isGen_iff _).1 hD.w_gen)]
  constructor
  · intro h
    refine ⟨Over.OverMorphism.ext h.1, fun χ y J J' hJ hJ' => ?_⟩
    obtain ⟨χ, rfl⟩ := hD.xe.surjective χ
    have e := pullGt_val hD h χ (𝟙 _) hJ hJ'
    simp only [Category.id_comp] at e
    rw [AddEquiv.symm_apply_apply, map_one, _root_.one_mul]
    exact e.symm
  · rintro ⟨hb, h⟩
    refine isPullGtF_of_val hD hF (congrArg (fun q => q.left) hb) fun χ y J J' hJ hJ' => ?_
    have e := h (hD.xe χ) y J J' hJ hJ'
    rw [AddEquiv.symm_apply_apply, map_one, _root_.one_mul] at e
    exact e.symm
variable (hG : GlobalFnsSt) (hF : Compat φ F)
include hG hF in
theorem exists_pullGt (g : GtPtF D F) : ∃ g', IsPullGtF φ hD F g g' := by
  obtain ⟨g', h⟩ := ArcTransport.exists_gtRel (pull_grp hD) hF.base (c_symm hD) ((isGen_iff _).1 hD.w_gen) hG
    (fun _ => 1) (fun _ _ => (_root_.mul_one _).symm) g
  exact ⟨g', (isPullGtF_iff hD hF _ _).2 h⟩
def pullGt : GtPtF D F →+ GtPtF D' F :=
  AddMonoidHom.mk' (fun g => (exists_pullGt hD hG hF g).choose) fun g g' => (isAdd_iff_eq _ _ _).1
    (ArcTransport.GtRel.isAdd (pull_grp hD) hF.base (c_symm hD) ((isGen_iff _).1 hD.w_gen) hG
      (fun _ => (_root_.mul_one _).symm) ((isPullGtF_iff hD hF _ _).1 (exists_pullGt hD hG hF g).choose_spec)
      ((isPullGtF_iff hD hF _ _).1 (exists_pullGt hD hG hF g').choose_spec)
      ((isPullGtF_iff hD hF _ _).1 (exists_pullGt hD hG hF (g + g')).choose_spec) ((isAdd_iff_eq _ _ _).2 rfl))
theorem isPullGtF_pullGt (g : GtPtF D F) : IsPullGtF φ hD F g (pullGt hD hG hF g) :=
  (exists_pullGt hD hG hF g).choose_spec
theorem pullGt_iota (hB : D.TauBimult) (hB' : D'.TauBimult) (x : D'.X) :
    pullGt hD hG hF (iota hB F (hD.xe x)) = iota hB' F x := by
  have h := isPullGtF_pullGt hD hG hF (iota hB F (hD.xe x))
  have hb : (pullGt hD hG hF (iota hB F (hD.xe x))).b = cP D' _ x := by
    refine ArcTransport.pushF_injective (pull_grp hD) hF.base (Over.OverMorphism.ext (h.1.trans ?_))
    rw [iota_b]
    exact ((cPoint_proj hD (T := TF (R := R) F) (T' := TF (R := R') F) (𝟙 _) (hF.base.trans (Category.id_comp _).symm) x).trans
      (Category.id_comp _)).symm
  refine gt_ext_val (hb.trans (iota_b _ _).symm) fun χ y J' hJ' => ?_
  obtain ⟨J, hJ⟩ := DegPull.exists_good' D.P.isLB (Z := Sp F) y
  have e := pullGt_val hD h χ (𝟙 _) hJ hJ'
  have e₁ := iota_val hB (F := F) (hD.xe x) (hD.xe χ) hJ
  have e₂ := tau_val hD (Z := Sp F) (𝟙 _ ≫ jFK (R := R) F) (𝟙 _ ≫ jFK (R := R') F) (by
    rw [Category.id_comp, Category.id_comp]; exact hF.sq) hJ hJ' x χ
  have a₁ : ∀ χ, (𝟙 (Sp F) ≫ jFK (R := R') F) ≫ D'.xK χ = 𝟙 (Sp F) ≫ (cP D' (TF (R := R') F) χ).left := fun χ =>
    (Category.assoc _ _ _).trans (congrArg (𝟙 _ ≫ ·) (Category.assoc _ _ _).symm)
  have a₂ : (𝟙 (Sp F) ≫ jFK (R := R') F) ≫ (1 : TK R' ⟶ D'.P.A).left = 𝟙 (Sp F) ≫ (1 : TF (R := R') F ⟶ D'.P.A).left :=
    (Category.assoc _ _ _).trans (congrArg (𝟙 _ ≫ ·) (Category.assoc _ _ _).symm)
  rw [a₁, a₁, a₁, a₂, cPoint_add, mul_comm (cP D' _ x), mul_right_comm _ (om _ _ _ _ _) (om _ _ _ _ _)] at e₂
  have e₃ : (om hD.w y J J' (𝟙 (Sp F) ≫ (cP D' _ χ * (pullGt hD hG hF (iota hB F (hD.xe x))).b).left))⁻¹ *
      om hD.w y J J' (𝟙 (Sp F) ≫ (cP D' (TF (R := R') F) χ).left) *
      om hD.w y J J' (𝟙 (Sp F) ≫ (pullGt hD hG hF (iota hB F (hD.xe x))).b.left) =
      (om hD.w y J J' (𝟙 (Sp F) ≫ (cP D' (TF (R := R') F) χ * cP D' _ x).left))⁻¹ *
      om hD.w y J J' (𝟙 (Sp F) ≫ (cP D' (TF (R := R') F) χ).left) *
      om hD.w y J J' (𝟙 (Sp F) ≫ (cP D' (TF (R := R') F) x).left) := by rw [hb]
  rw [e₃] at e
  exact (mul_left_cancel (e.symm.trans (e₁.trans e₂))).trans (iota_val hB' x χ hJ').symm
section Action
variable {O : Type} [CommRing O] [StarRing O] [Module O D.X] [Module O D'.X] {oa : D.OAct O} {oa' : D'.OAct O}
  (hx : ∀ (a : O) y, hD.xe (a • y) = a • hD.xe y)
  (ho : ∀ a, (oa'.onB.act a).left ≫ proj hD = proj hD ≫ (oa.onB.act a).left)
end Action
section Qk
variable (hB : D.TauBimult) (hB' : D'.TauBimult) {k : ℕ}
def pullQk (p : QkPt D F k) : QkPt D' F k :=
  qkMk hB' (hD.xe.symm p.y) (pullGt hD hG hF p.g) (by
    rw [← map_nsmul, qk_nsmul hB, ← pullGt_iota hD hG hF hB hB', AddEquiv.apply_symm_apply])
end Qk
end GlobalTheory.ArcPull


