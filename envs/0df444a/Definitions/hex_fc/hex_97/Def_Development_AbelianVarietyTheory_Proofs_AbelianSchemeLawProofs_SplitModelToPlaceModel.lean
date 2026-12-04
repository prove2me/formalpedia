-- Prove2me | Definitions.hex_fc.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitModelToPlaceModel
-- name    : Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitModelToPlaceModel
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T13:05:14.991248+00:00
-- url     : https://prove2.me/theorems/fc975d99-d558-5037-9089-833230e880e6
-- title:
--   Split Model To Place Model
-- statement:
--   Definitions and structural lemmas for Split Model To Place Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/SplitModelToPlaceModel.lean

import Mathlib
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_98.hex_bc.Def_Development_AbelianVarietyTheory_BlockTheory_AbelianSchemeLaw_PolarizedAbelianVarieties
import Definitions.hex_b4.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOfQuasiAffine
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_17.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_KTrivOfUnimodular
import Definitions.hex_a7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsProperHomOfRelAmple
import Theorems.hex_8e.hex_3f.Thm_GlobalTheory_AbLaw_isLB_pw
import Theorems.hex_46.hex_3c.Thm_GlobalTheory_AmpleStabFinite_cls_pw
import Theorems.hex_46.hex_eb.Thm_GlobalTheory_AmpleStabFinite_eq_pull_of_local
import Theorems.hex_f4.hex_5c.Thm_GlobalTheory_AmpleStabFinite_surj_of_isPullback
import Theorems.hex_30.hex_e9.Thm_GlobalTheory_CechPic_cls_cube_two
import Theorems.hex_a1.hex_d0.Thm_GlobalTheory_CechPic_cls_lbPow
import Theorems.hex_7f.hex_2a.Thm_GlobalTheory_CechPic_cls_linComb
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_4c.hex_95.Thm_GlobalTheory_CechPic_pull_lam
import Theorems.hex_85.hex_e4.Thm_GlobalTheory_CechPic_sym_of_isSymmetric
import Theorems.hex_66.hex_c2.Thm_GlobalTheory_HermTensorKernel_translDiff_iff
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_e8.hex_5a.Thm_GlobalTheory_ProjSpace_relAmple_iff
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_db.hex_65.Thm_GlobalTheory_Retract_exists_affine
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_c1.hex_ce.Thm_GlobalTheory_UU_kTriv_iff_forall
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_4e.hex_2a.Thm_GlobalTheory_ZH_isProper_hom_of_relAmple
import Theorems.hex_78.hex_b3.Thm_GlobalTheory_exists_sec_nonzeroLocus_eq_of_lbIso
import Theorems.hex_ec.hex_9f.Thm_GlobalTheory_globalFns_holds
import Theorems.hex_da.hex_d6.Thm_GlobalTheory_isAmpleLB_of_relAmple
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_bd.hex_c2.Thm_GlobalTheory_relAmple_of_isAmpleLB
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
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
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val


set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
namespace GlobalTheory.PolCompare
open GlobalTheory.CechPic GlobalTheory.HermTensorKernel
section Ample
variable {X : Scheme.{0}} {L : LB X}
theorem powLB_eq_pw (L : LB X) (n : ℕ) : IndefiniteRowSideFullHecke.PolarizedAbelianVarieties.powLB L n = AbLaw.pw L n := by
  unfold IndefiniteRowSideFullHecke.PolarizedAbelianVarieties.powLB AbLaw.pw
  simp only [zpow_natCast]
theorem isLB_powLB (hL : L.IsLB) (n : ℕ) : (IndefiniteRowSideFullHecke.PolarizedAbelianVarieties.powLB L n).IsLB :=
  powLB_eq_pw L n ▸ AbLaw.isLB_pw hL n
theorem lbIso_powLB (hL : L.IsLB) (n : ℕ) : LBIso (IndefiniteRowSideFullHecke.PolarizedAbelianVarieties.powLB L n) (lbPow L n) := by
  refine (cls_eq_iff (isLB_powLB hL n) (isLB_lbPow hL n)).1 ?_
  rw [cls_lbPow hL, ← natCast_zsmul, ← AmpleStabFinite.cls_pw hL]
  simp only [powLB_eq_pw]
theorem isAmpleLB_iff (hL : L.IsLB) : GlobalTheory.IsAmpleLB L ↔ IndefiniteRowSideFullHecke.PolarizedAbelianVarieties.IsAmpleLB L := by
  refine ⟨fun h => ⟨h.compactSpace, fun x => ?_⟩, fun h => ⟨hL, h.1, fun x => ?_⟩⟩
  · obtain ⟨n, hn, s, hs, ha⟩ := h.exists_affine x
    obtain ⟨t, ht⟩ := exists_sec_nonzeroLocus_eq_of_lbIso (isLB_powLB hL n) (isLB_lbPow hL n) (lbIso_powLB hL n) s
    exact ⟨n, hn, t, ht.ge hs, (congrArg IsAffineOpen ht).mpr ha⟩
  · obtain ⟨n, hn, s, hs, ha⟩ := h.2 x
    obtain ⟨t, ht⟩ := exists_sec_nonzeroLocus_eq_of_lbIso (isLB_lbPow hL n) (isLB_powLB hL n)
      (lbIso_powLB hL n).symm s
    exact ⟨n, hn, t, ht.ge hs, ht ▸ ha⟩
end Ample
section Conditions
variable {S : Scheme.{0}} (A : Over S) [GrpObj A] {L : LB A.left}
theorem rigidified_iff (L : LB A.left) : Out.Rigidified A L ↔ IndefiniteRowSideFullHecke.PolarizedAbelianVarieties.IsRigidified A L := Iff.rfl
theorem sym_iff_locZero (hL : L.IsLB) :
    Out.Sym A L ↔ ∀ s : S, ∃ U : S.Opens, s ∈ U ∧
      pull (A.hom ⁻¹ᵁ U).ι (pull (GrpObj.inv : A ⟶ A).left (cls L hL) - cls L hL) = 0 := by
  refine forall_congr' fun _ => exists_congr fun U => and_congr_right fun _ => ?_
  refine (cls_eq_zero_iff (LB.isLB_linComb hL _ _)).symm.trans ?_
  rw [cls_linComb hL, Fin.sum_univ_two]
  show (1 : ℤ) • pull ((A.hom ⁻¹ᵁ U).ι ≫ (GrpObj.inv : A ⟶ A).left) (cls L hL) +
      (-1 : ℤ) • pull (A.hom ⁻¹ᵁ U).ι (cls L hL) = 0 ↔ _
  rw [one_zsmul, neg_one_zsmul, map_sub, sub_eq_add_neg, pull_comp]
theorem isSymmetric_iff_cls (hL : L.IsLB) :
    IndefiniteRowSideFullHecke.PolarizedAbelianVarieties.IsSymmetric A L ↔ pull (GrpObj.inv : A ⟶ A).left (cls L hL) - cls L hL = 0 :=
  (cls_eq_iff (pull_isLB hL _) hL).symm.trans sub_eq_zero.symm
theorem sym_of_isSymmetric (hL : L.IsLB) (h : IndefiniteRowSideFullHecke.PolarizedAbelianVarieties.IsSymmetric A L) : Out.Sym A L :=
  (sym_iff_locZero A hL).2 fun _ => ⟨⊤, trivial, by rw [(isSymmetric_iff_cls A hL).1 h, map_zero]⟩
theorem sym_iff (hA : IsAbelianScheme A) (hL : L.IsLB) : Out.Sym A L ↔ IndefiniteRowSideFullHecke.PolarizedAbelianVarieties.IsSymmetric A L := by
  refine ⟨fun h => (isSymmetric_iff_cls A hL).2 ?_, sym_of_isSymmetric A hL⟩
  have e : eSec A ≫ (GrpObj.inv : A ⟶ A).left = eSec A := congrArg (fun q => q.left) (GrpObj.one_inv (G := A))
  have key := AmpleStabFinite.eq_pull_of_local A.hom (eSec A) (Over.w η[A])
    (fun V => AmpleStabFinite.surj_of_isPullback globalFns_holds hA (IsPullback.of_hasPullback _ _)) _
    ((sym_iff_locZero A hL).1 h)
  rw [key, pull_comp, map_sub, ← pull_comp (eSec A), e, sub_self, map_zero]
theorem relAmple_iff_isProper_and (hL : L.IsLB) :
    Out.RelAmple A L ↔ IsProper A.hom ∧ IndefiniteRowSideFullHecke.PolarizedAbelianVarieties.IsRelAmple A L := by
  constructor
  · intro h
    have := ZH.isProper_hom_of_relAmple h
    exact ⟨this, inferInstance, fun V hV =>
      (isAmpleLB_iff (LB.isLB_pull hL _)).1 (isAmpleLB_of_relAmple A hL h V hV)⟩
  · rintro ⟨_, -, h⟩
    exact relAmple_of_isAmpleLB A hL fun V hV => (isAmpleLB_iff (LB.isLB_pull hL _)).2 (h V hV)
theorem relAmple_iff (hA : IsProper A.hom) (hL : L.IsLB) : Out.RelAmple A L ↔ IndefiniteRowSideFullHecke.PolarizedAbelianVarieties.IsRelAmple A L :=
  (relAmple_iff_isProper_and A hL).trans (and_iff_right hA)
theorem memK_iff_cls (hL : L.IsLB) {T : Over S} (x : T ⟶ A) :
    IndefiniteRowSideFullHecke.PolarizedAbelianVarieties.MemK A L x ↔ lam (cls L hL) (fst T A ≫ x) (snd T A) = 0 := by
  have hΛ : (abelian₂ A L).IsLB := LB.isLB_linComb hL _ _
  refine (cls_eq_zero_iff (pull_isLB hΛ _)).symm.trans ?_
  have e : cls _ hΛ = lam (cls L hL) (fst A A) (snd A A) := cls_cube_two hL _ _ hΛ
  rw [cls_pull hΛ, e, pull_lam, whiskerRight_fst, whiskerRight_snd]
theorem inK_of_memK (hL : L.IsLB) {T : Over S} {x : T ⟶ A} (h : IndefiniteRowSideFullHecke.PolarizedAbelianVarieties.MemK A L x) : UU.InK A L x :=
  (translDiff_iff hL x).2 fun _ => ⟨⊤, trivial, fun _ _ _ => by rw [(memK_iff_cls A hL x).1 h, map_zero]⟩
theorem exists_memK_of_inK (hL : L.IsLB) {T : Over S} {x : T ⟶ A} (h : UU.InK A L x) (p : T.left) :
    ∃ V : T.left.Opens, p ∈ V ∧
      IndefiniteRowSideFullHecke.PolarizedAbelianVarieties.MemK A L ((Over.homMk V.ι rfl : Over.mk (V.ι ≫ T.hom) ⟶ T) ≫ x) := by
  obtain ⟨V, hV, H⟩ := (translDiff_iff hL x).1 h p
  refine ⟨V, hV, (memK_iff_cls A hL _).2 ?_⟩
  let i : Over.mk (V.ι ≫ T.hom) ⟶ T := Over.homMk V.ι rfl
  have H' := H _ (i ▷ A).left fun y => by
    have e := congrArg (fun q => q.left y) (whiskerRight_fst i A)
    exact (congrArg (· ∈ V) e).mpr ((fst _ A).left y).2
  rwa [pull_lam, whiskerRight_fst_assoc, whiskerRight_snd] at H'
theorem kTriv_iff (hL : L.IsLB) : Out.KTriv A L ↔ IndefiniteRowSideFullHecke.PolarizedAbelianVarieties.KTrivial A L := by
  rw [UU.kTriv_iff_forall]
  refine ⟨fun h T x hx => h T x (inK_of_memK A hL hx), fun h T x hx => ?_⟩
  refine Over.OverMorphism.ext (Scheme.hom_ext_of_forall x.left (1 : T ⟶ A).left fun p => ?_)
  obtain ⟨V, hV, H⟩ := exists_memK_of_inK A hL hx p
  exact ⟨V, hV, congrArg (fun q => q.left) ((h _ _ H).trans
    (MonObj.comp_one (Over.homMk V.ι rfl : Over.mk (V.ι ≫ T.hom) ⟶ T)).symm)⟩
end Conditions
variable {S : Scheme.{0}}
def toIndefiniteRowSideFullHecke (P : Out.PolAV S) : IndefiniteRowSideFullHecke.PolarizedAbelianVarieties.PolAV S P.g where
  A := P.A
  isAbelian := P.isAb
  relDim := P.smoothDim
  L := P.L
  isLB := P.isLB
  rigidified := (rigidified_iff P.A P.L).1 P.rigid
  symmetric := (sym_iff P.A P.isAb P.isLB).1 P.sym
  relAmple := (relAmple_iff P.A P.isAb.proper P.isLB).1 P.ample
  kTrivial := (kTriv_iff P.A P.isLB).1 P.ktriv
def split_model_to_place_model {g : ℕ} (Q : IndefiniteRowSideFullHecke.PolarizedAbelianVarieties.PolAV S g) : Out.PolAV S where
  A := Q.A
  isAb := Q.isAbelian
  g := g
  smoothDim := Q.relDim
  L := Q.L
  isLB := Q.isLB
  rigid := (rigidified_iff Q.A Q.L).2 Q.rigidified
  sym := (sym_iff Q.A Q.isAbelian Q.isLB).2 Q.symmetric
  ample := (relAmple_iff Q.A Q.isAbelian.proper Q.isLB).2 Q.relAmple
  ktriv := (kTriv_iff Q.A Q.isLB).2 Q.kTrivial
def polAVEquiv (S : Scheme.{0}) : Out.PolAV S ≃ Σ g : ℕ, IndefiniteRowSideFullHecke.PolarizedAbelianVarieties.PolAV S g where
  toFun P := ⟨P.g, toIndefiniteRowSideFullHecke P⟩
  invFun Q := split_model_to_place_model Q.2
  left_inv _ := rfl
  right_inv _ := rfl
def polAVEquivDim (S : Scheme.{0}) (g : ℕ) : {P : Out.PolAV S // P.g = g} ≃ IndefiniteRowSideFullHecke.PolarizedAbelianVarieties.PolAV S g where
  toFun P := P.2 ▸ toIndefiniteRowSideFullHecke P.1
  invFun Q := ⟨split_model_to_place_model Q, rfl⟩
  left_inv := by rintro ⟨P, rfl⟩; rfl
  right_inv _ := rfl
end GlobalTheory.PolCompare


