-- Prove2me | Definitions.hex_c6.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRankOneIdem
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRankOneIdem
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T00:32:30.11669+00:00
-- url     : https://prove2.me/theorems/c63e25a4-6b3e-5577-a4ad-8cd3df7c16dc
-- title:
--   Is Rank One Idem
-- statement:
--   Definitions and structural lemmas for Is Rank One Idem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsRankOneIdem.lean

import Mathlib
import Definitions.hex_a2.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Subsingleton
import Definitions.hex_4b.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRepFam
import Definitions.hex_be.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DrinfeldLevel
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_CMLattice_embAll_apply
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_42.hex_a6.Thm_GlobalTheory_IwLevel_htAct_act
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_71.hex_c3.Thm_GlobalTheory_ThetaModelGroup_RegOn_mono
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_4d.hex_6a.Thm_GlobalTheory_evalPair_C
import Theorems.hex_ac.hex_16.Thm_GlobalTheory_evalPair_X
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.CMLattice.embAll_apply
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.IwLevel.htAct_act
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.evalPair_C
attribute [local simp] GlobalTheory.evalPair_X
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped NumberField
namespace GlobalTheory.DrinLev.HT
open GlobalTheory.UPel.HT GlobalTheory.IwLevel
variable {p : ℕ} [Fact p.Prime]
abbrev powO (D : Datum p) (w : Ideal (𝓞 D.F)) (m : ℕ) : Ideal D.O := (w ^ m).map (algebraMap (𝓞 D.F) D.O)
def IsRankOneIdem (D : Datum p) (w : Ideal (𝓞 D.F)) (m : ℕ) (e : D.O) : Prop :=
  e * e - e ∈ powO D w m ∧ (∀ x : D.O, ∃ c : 𝓞 D.F, e * x * e - algebraMap (𝓞 D.F) D.O c * e ∈ powO D w m) ∧
    e ∉ powO D w 1
variable {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {N : ℕ} {S S' : Scheme.{0}}
def IsEpsTors {s : S ⟶ Sp R} (o : Obj b N s) (w : Ideal (𝓞 D.F)) (m : ℕ) (e : D.O) {T : Over S} (x : T ⟶ o.A) :
    Prop :=
  KilledBy (htAct o) (powO D w m) x ∧ x ≫ o.act.act e = x
structure SubRep (A : Over S) (P : ∀ {T : Over S}, (T ⟶ A) → Prop) where

  Z : Over S

  incl : Z ⟶ A
  mono : Mono incl
  pts : ∀ (T : Over S) (x : T ⟶ A), P x ↔ ∃ y, y ≫ incl = x
def SubRep.unit (A : Over S) [GrpObj A] : SubRep A (fun x => x = 1) where
  Z := 𝟙_ (Over S)
  incl := 1
  mono := ⟨fun g h _ => toUnit_unique g h⟩
  pts T x := ⟨fun h => ⟨toUnit T, by rw [MonObj.comp_one, h]⟩, fun ⟨y, hy⟩ => hy ▸ MonObj.comp_one y⟩
structure HTLevel {s : S ⟶ Sp R} (o : Obj b N s) (w : Ideal (𝓞 D.F)) (m : ℕ) (e : D.O) where

  α : (Fin D.n → 𝓞 D.F ⧸ w ^ m) → (𝟙_ (Over S) ⟶ o.A)
  map_add : ∀ x y, α (x + y) = α x * α y
  map_smul : ∀ (c : 𝓞 D.F) x, α (c • x) = α x ≫ o.act.act (algebraMap (𝓞 D.F) D.O c)
  full : ∃ (G : SubRep o.A (IsEpsTors o w m e)) (β : (Fin D.n → 𝓞 D.F ⧸ w ^ m) → (𝟙_ (Over S) ⟶ G.Z)),
    (∀ x, β x ≫ G.incl = α x) ∧ IsFullSet G.Z β
structure ObjLev (b : Base D R) (N : ℕ) (w : Ideal (𝓞 D.F)) (m : ℕ) (e : D.O) (s : S ⟶ Sp R) where

  obj : Obj b N s

  lev : HTLevel obj w m e
def ObjLevMap {w : Ideal (𝓞 D.F)} {m : ℕ} {e : D.O} {s' : S' ⟶ Sp R} {s : S ⟶ Sp R} (o' : ObjLev b N w m e s')
    (o : ObjLev b N w m e s) (f : S' ⟶ S) : Prop :=
  ∃ φ : ObjMap o'.obj o.obj f, ∀ x, (o'.lev.α x).left ≫ φ.φ = f ≫ (o.lev.α x).left
structure LevRep (b : Base D R) (N : ℕ) (w : Ideal (𝓞 D.F)) (m : ℕ) (e : D.O) where

  X : Scheme.{0}

  s : X ⟶ Sp R

  univ : ObjLev b N w m e s
  rep : ∀ (S : Scheme.{0}) (s' : S ⟶ Sp R) (o : ObjLev b N w m e s'),
    ∃! f : S ⟶ X, f ≫ s = s' ∧ ObjLevMap o univ f
namespace LevRep
variable {w : Ideal (𝓞 D.F)} {m : ℕ} {e : D.O}
def forget (M : LevRep b N w m e) (F₀ : RepFam b N) : M.X ⟶ F₀.X :=
  (F₀.rep M.X M.s M.univ.obj).exists.choose
def Proj (M : LevRep b N w m e) : Prop := IsProjOver M.s
def Regular (M : LevRep b N w m e) : Prop := ∀ x : M.X, IsRegularLocalRing (M.X.presheaf.stalk x)
def FinFlat (M : LevRep b N w m e) (F₀ : RepFam b N) : Prop :=
  IsFinite (M.forget F₀) ∧ Flat (M.forget F₀)
end LevRep
structure LevModel (M₀ : Model b N) (w : Ideal (𝓞 D.F)) (m : ℕ) (e : D.O) extends LevRep b N w m e where
  proj : toLevRep.Proj
  regular : toLevRep.Regular
  finFlat : toLevRep.FinFlat M₀.toRepFam
section Basic₂
example (D : Datum p) (w : Ideal (𝓞 D.F)) (e : D.O) (he : e ∉ powO D w 1) : IsRankOneIdem D w 0 e := by
  have h : powO D w 0 = ⊤ := by
    rw [powO, pow_zero, Ideal.one_eq_top]
    exact (Ideal.eq_top_iff_one _).2 (by simpa using Ideal.mem_map_of_mem (algebraMap (𝓞 D.F) D.O) (Submodule.mem_top (x := (1 : 𝓞 D.F))))
  refine ⟨?_, fun x => ⟨0, ?_⟩, he⟩ <;> simp [h]
example {s : S ⟶ Sp R} (o : Obj b N s) (w : Ideal (𝓞 D.F)) (m : ℕ) (e : D.O) :
    IsEpsTors o w m e (1 : 𝟙_ (Over S) ⟶ o.A) := by
  have := o.act.hom e
  refine ⟨fun a _ => ?_, ?_⟩
  · have := (htAct o).hom a
    exact MonObj.one_comp _
  · exact MonObj.one_comp _
end Basic₂
end GlobalTheory.DrinLev.HT


