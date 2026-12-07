-- Prove2me | Definitions.hex_29.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSymplecticOfTranslFixed
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSymplecticOfTranslFixed
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T20:50:28.583052+00:00
-- url     : https://prove2.me/theorems/29292d7a-b152-56e9-bb83-5f5196d255b6
-- title:
--   Is Symplectic Of Transl Fixed
-- statement:
--   Definitions and structural lemmas for Is Symplectic Of Transl Fixed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsSymplecticOfTranslFixed.lean

import Mathlib
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_6d.hex_2e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_SiegelFamilyZetaUnit
import Definitions.hex_c1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelObjectPullbackExistsAndPrincipal
import Definitions.hex_f5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIdCompCancel
import Definitions.hex_14.hex_96.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsSharpAndPrim
import Definitions.hex_1e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GeneratorExtendsFromGenericFibreValuationRing
import Definitions.hex_e3.hex_99.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ImportsBis
import Definitions.hex_21.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardTorsionAbelianVariety
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_af.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsCommVOfLe
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Theorems.hex_51.hex_44.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_diag
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_fc.hex_78.Thm_GlobalTheory_BilinCalc_main
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_b1.hex_ca.Thm_GlobalTheory_CommPairing_weilIs_pull
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_EffCartierData_pull_comp
import Theorems.hex_d6.hex_cd.Thm_GlobalTheory_EighthPower_map_unitS
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_3c.hex_88.Thm_GlobalTheory_PairingLocus_pow_eq_one
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_47.hex_0c.Thm_GlobalTheory_SiegelPull_diag_iso
import Theorems.hex_a0.hex_d2.Thm_GlobalTheory_SiegelPull_lift_sq
import Theorems.hex_26.hex_b2.Thm_GlobalTheory_SiegelPull_push_injective
import Theorems.hex_cd.hex_c5.Thm_GlobalTheory_SiegelPull_push_secPull
import Theorems.hex_1d.hex_93.Thm_GlobalTheory_SiegelPull_secPull_left
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_6d.hex_3a.Thm_GlobalTheory_UnitBallVal_main
import Theorems.hex_b9.hex_2c.Thm_GlobalTheory_WeilCube_weilIs_pull
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_ec.hex_9f.Thm_GlobalTheory_globalFns_holds
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_84.hex_37.Thm_GlobalTheory_pol_pull
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_d8.hex_11.Thm_GlobalTheory_weilIs_grpPullback_of_comm
import Theorems.hex_37.hex_5f.Thm_P2M_GlobalTheory_SiegelPull_push_secPull__2fba64864566
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_08.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Rosenlicht_toUnit_left
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelFamilyZetaUnit GlobalTheory.CechPic GlobalTheory.MatrixBundle GlobalTheory.SiegelPull GlobalTheory.SiegelPullComp GlobalTheory.EighthPower GlobalTheory.ZM
open scoped CategoryTheory.Obj
namespace GlobalTheory.SiegelTypings
theorem zp_eq_cycloLocal {p : ℕ} (hp : p.Prime) (M : ℕ) : ZP p M = cycloLocal p M := by
  refine le_antisymm (Subring.closure_le.2 ?_) (Subring.closure_le.2 ?_)
  · rintro x (hx | ⟨n, hn, rfl⟩)
    · exact Subring.subset_closure (Or.inr hx)
    · refine Subring.subset_closure (Or.inl ⟨(n : ℚ)⁻¹, ?_, by simp⟩)
      have h0 : n ≠ 0 := by
        rintro rfl
        exact hp.one_lt.ne' (by simpa using hn)
      rw [Rat.inv_natCast_den, if_neg h0]
      exact (hp.coprime_iff_not_dvd).1 hn.symm
  · rintro x (⟨q, hq, rfl⟩ | hx)
    · rw [Rat.cast_def, div_eq_mul_inv]
      exact Subring.mul_mem _ (intCast_mem _ _)
        (Subring.subset_closure (Or.inr ⟨q.den, ((hp.coprime_iff_not_dvd).2 hq).symm, rfl⟩))
    · exact Subring.subset_closure (Or.inl hx)
section Labels
variable {h : ℕ} (M : ℕ)
def red (a : Fin h ⊕ Fin h → ℤ) : Std h M := (fun i => (a (.inl i) : ZMod M), fun i => (a (.inr i) : ZMod M))
variable {M}
def lft (a : Std h M) : Fin h ⊕ Fin h → ℤ := Sum.elim (fun i => (a.1 i).cast) fun i => (a.2 i).cast
theorem red_lft (a : Std h M) : red M (lft a) = a := by
  ext i <;> simp [red, lft]
theorem red_add (a b : Fin h ⊕ Fin h → ℤ) : red M (a + b) = red M a + red M b := by
  ext i <;> simp [red]
theorem red_eq_iff (a b : Fin h ⊕ Fin h → ℤ) : red M a = red M b ↔ ∃ c, a = b + M • c := by
  constructor
  · intro e
    have d : ∀ j, (M : ℤ) ∣ a j - b j := by
      rintro (i | i)
      · exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrArg Prod.fst e) i).symm
      · exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrArg Prod.snd e) i).symm
    choose c hc using d
    exact ⟨c, funext fun j => by simp [← hc j]⟩
  · rintro ⟨c, rfl⟩
    ext i <;> simp [red]
theorem red_zero : red M (0 : Fin h ⊕ Fin h → ℤ) = 0 := by
  ext i <;> simp [red]
theorem stdForm_red (a b : Fin h ⊕ Fin h → ℤ) : stdForm (red M a) (red M b) = (omegaStd a b : ZMod M) := by
  simp [stdForm, red, omegaStd]
theorem pow_form {U : Type} [CommGroup U] (hM : M ≠ 0) {z : U} (hz : z ^ M = 1) (a b : Fin h ⊕ Fin h → ℤ) :
    z ^ (2 * stdForm (red M a) (red M b)).val = z ^ (2 * omegaStd a b) := by
  have : NeZero M := ⟨hM⟩
  rw [← zpow_natCast]
  obtain ⟨c, hc⟩ : (M : ℤ) ∣ 2 * omegaStd a b - ((2 * stdForm (red M a) (red M b)).val : ℕ) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (by simp [stdForm_red])
  rw [sub_eq_iff_eq_add.1 hc, zpow_add, zpow_mul, zpow_natCast z M, hz, one_zpow, _root_.one_mul]
end Labels
section Objects
variable {h M : ℕ} {B B' : Type} [CommRing B] [CommRing B'] {S S' : Scheme.{0}} {s : S ⟶ Sp B} {s' : S' ⟶ Sp B'}
def lvOf {ζ : B} (o : SiegPre h M ζ s) (a : Std h M) : 𝟙_ (Over S) ⟶ o.A := o.lev (lft a)
theorem lev_zero {ζ : B} (o : SiegPre h M ζ s) : o.lev 0 = 1 := by
  have e := o.lev_add 0 0
  rw [add_zero] at e
  exact left_eq_mul.1 e
theorem lev_nsmul {ζ : B} (o : SiegPre h M ζ s) (n : ℕ) (a) : o.lev (n • a) = o.lev a ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero, lev_zero]
  | succ n ih => rw [succ_nsmul, o.lev_add, ih, pow_succ]
theorem lvOf_red {ζ : B} (o : SiegPre h M ζ s) (a) : lvOf o (red M a) = o.lev a := by
  obtain ⟨c, hc⟩ := (red_eq_iff _ _).1 (red_lft (red M a))
  rw [lvOf, hc, o.lev_add, lev_nsmul, o.lev_tors, _root_.mul_one]
theorem unit_eq (ζ : Bˣ) (n : ℕ) :
    Units.map ((𝟙_ (Over S)).hom ≫ s).appTop.hom.toMonoidHom (unitOn (ζ ^ n)) = unitS s (ζ ^ n) :=
  congrArg (fun q : S ⟶ Sp B => unitS q (ζ ^ n)) (Category.id_comp s)
def ofTriple {ζ : Bˣ} (hM : M ≠ 0) (hζ : ζ ^ M = 1) (A : Over S) [GrpObj A] (P : LB (A ⊗ A).left)
    (lv : Std h M → (𝟙_ (Over S) ⟶ A)) (h₁ : IsSymmetricPair h A P) (h₂ : IsLevel A lv)
    (h₃ : IsSymplectic ζ s A P lv) : SiegPre h M (ζ : B) s :=
  haveI := h₁.1.comm
  have z₀ : lv 0 = 1 := by
    have e := h₂.1 0 0
    rw [add_zero] at e
    exact left_eq_mul.1 e
  { A := A
    ab := h₁.1
    P := P
    isLB := h₁.2.2.1
    rig₁ := h₁.2.2.2.1
    rig₂ := h₁.2.2.2.2.1
    symm := h₁.2.2.2.2.2
    lev := fun a => lv (red M a)
    lev_add := fun a b => by rw [red_add, h₂.1]
    lev_tors := fun a => by
      have e : ∀ n : ℕ, lv (n • red M a) = lv (red M a) ^ n := fun n => by
        induction n with
        | zero => rw [zero_smul, pow_zero, z₀]
        | succ n ih => rw [succ_nsmul, h₂.1, ih, pow_succ]
      rw [← e, show M • red M a = 0 by ext i <;> simp, z₀]
    geom := fun k _ _ x β z hx hz => by
      obtain ⟨i, j⟩ := h₂.2 k x
      refine ⟨fun a => ?_, fun g hg => ?_, fun a b => ?_⟩
      · refine Iff.trans ?_ ((red_eq_iff (M := M) a 0).trans (by simp only [zero_add]))
        rw [red_zero, ← i.eq_iff]
        beta_reduce
        rw [z₀, MonObj.comp_one]
      · obtain ⟨a, ha⟩ := (j g).1 hg
        exact ⟨lft a, by rw [red_lft, ha]⟩
      · have w := CommPairing.weilIs_pull globalFns_holds h₁.1 (pull_isLB h₁.2.2.1 _) (toUnit (Over.mk x))
          (h₃ (red M a) (red M b))
        have e : Units.map (toUnit (Over.mk x)).left.appTop.hom.toMonoidHom
            (Units.map ((𝟙_ (Over S)).hom ≫ s).appTop.hom.toMonoidHom
              (unitOn (ζ ^ (2 * stdForm (red M a) (red M b)).val))) = unitOn (z ^ (2 * omegaStd a b)) := by
          rw [unit_eq, pow_form hM hζ, Over.toUnit_left]
          refine (map_unitS hx _).trans (congrArg unitOn ?_)
          rw [map_zpow]
          exact congrArg (· ^ (2 * omegaStd a b)) (Units.ext hz.symm)
        exact e ▸ w }
end Objects
section Symplectic
variable {h M : ℕ} {B B' : Type} [CommRing B] [CommRing B'] {S S' : Scheme.{0}} {s : S ⟶ Sp B} {s' : S' ⟶ Sp B'}
def TranslFixed {ζ : B} (o : SiegPre h M ζ s) : Prop :=
  ∀ a, (M : ℤ) • cls o.diag (pull_isLB o.isLB _) =
    (M : ℤ) • pull ((toUnit o.A ≫ o.lev a) * 𝟙 o.A).left (cls o.diag (pull_isLB o.isLB _))
end Symplectic
section Along
variable {h M : ℕ} {B B' : Type} [CommRing B] [CommRing B'] {S S' : Scheme.{0}} {s : S ⟶ Sp B} {s' : S' ⟶ Sp B'}
  {ζ : B} {ζ' : B'}
def ofPullback (o : SiegPre h M ζ s) (f : S' ⟶ S) (A : Over S') [GrpObj A] (P : LB (A ⊗ A).left)
    (lv : Std h M → (𝟙_ (Over S') ⟶ A)) (hP : P.IsLB) (H : IsPullbackTriple A P lv o.A o.P (lvOf o) f) :
    SiegPre h M ζ (f ≫ s) :=
  have main : IsAbelianScheme A ∧ IsTrivial (P.pull (lift (1 : A ⟶ A) (𝟙 A)).left) ∧
      IsTrivial (P.pull (lift (𝟙 A) (1 : A ⟶ A)).left) ∧ LBIso P (P.pull (lift (snd A A) (fst A A)).left) ∧
      (∀ a b, lv (red M (a + b)) = lv (red M a) * lv (red M b)) ∧ (∀ a, lv (red M a) ^ M = 1) ∧
      ∀ (k : Type) [Field k] [IsAlgClosed k] (x : Sp k ⟶ S') (β : B →+* k) (z : kˣ), x ≫ f ≫ s = spMap β →
        (z : k) = β ζ → (∀ a, (toUnit (Over.mk x) ≫ lv (red M a) = 1 ↔ ∃ b, a = M • b)) ∧
        (∀ g : Over.mk x ⟶ A, g ^ M = 1 → ∃ a, toUnit _ ≫ lv (red M a) = g) ∧
        ∀ a b, Out.WeilIs A (P.pull (lift (𝟙 A) (𝟙 A)).left) M (toUnit (Over.mk x) ≫ lv (red M a))
          (toUnit _ ≫ lv (red M b)) (unitOn (z ^ (2 * omegaStd a b))) := by
    obtain ⟨φ, φ₂, pb, s₁, s₂, iso, hl⟩ := H
    have sq : IsSquare φ φ₂ := ⟨s₁, s₂⟩
    have hD : o.diag.IsLB := pull_isLB o.isLB _
    have hc : cls P hP = pull φ₂ (cls o.P o.isLB) := (cls_eq_iff _ (pull_isLB o.isLB _)).2 iso
    have l : ∀ a, lv (red M a) = SiegelPull.secPull pb (o.lev a) := fun a => Over.OverMorphism.ext
      (pb.1.hom_ext (by rw [hl, lvOf_red, secPull_left]) (by rw [Over.w, Over.w]))
    let U : Over.mk (A.hom ≫ f) ⟶ o.A := Over.homMk φ pb.1.w
    have o₁ : (1 : A ⟶ A).left ≫ φ = φ ≫ (1 : o.A ⟶ o.A).left :=
      congrArg (fun q => q.left) ((map_one (pushHom pb A)).trans (MonObj.comp_one U).symm)
    have ax : ∀ (x y : A ⟶ A) (x₀ y₀ : o.A ⟶ o.A), x.left ≫ φ = φ ≫ x₀.left → y.left ≫ φ = φ ≫ y₀.left →
        IsTrivial (o.P.pull (lift x₀ y₀).left) → IsTrivial (P.pull (lift x y).left) := fun x y x₀ y₀ hx hy H => by
      refine (cls_eq_zero_iff (pull_isLB hP _)).1 ?_
      have e : (lift x y).left ≫ φ₂ = φ ≫ (lift x₀ y₀).left := (Category.id_comp _).symm.trans
        (lift_sq sq (T := Over.mk (A.hom ≫ f)) (𝟙 A.left) x y φ x₀ y₀ ((Category.id_comp _).trans hx)
          ((Category.id_comp _).trans hy))
      rw [cls_pull hP, hc, ← pull_comp, e, pull_comp, ← cls_pull o.isLB _ (pull_isLB o.isLB _),
        (cls_eq_zero_iff _).2 H, map_zero]
    refine ⟨(pol_pull _ _ _ _ f φ _ _ hD (pull_isLB hP _) o.ab pb (diag_iso sq iso)).1,
      ax _ _ _ _ o₁ (by simp) o.rig₁, ax _ _ _ _ (by simp) o₁ o.rig₂, ?_, fun a b => ?_, fun a => ?_,
      fun k _ _ x β z hx hz => ?_⟩
    · refine (cls_eq_iff hP (pull_isLB hP _)).1 ?_
      have e : (lift (snd A A) (fst A A)).left ≫ φ₂ = φ₂ ≫ (lift (snd o.A o.A) (fst o.A o.A)).left :=
        (Category.id_comp _).symm.trans (lift_sq sq (T := Over.mk ((A ⊗ A).hom ≫ f)) (𝟙 (A ⊗ A).left) _ _ φ₂ _ _
          ((Category.id_comp _).trans s₂.symm) ((Category.id_comp _).trans s₁.symm))
      rw [cls_pull hP, hc, ← pull_comp, e, pull_comp]
      exact congrArg (pull φ₂) ((cls_eq_iff o.isLB (pull_isLB o.isLB _)).2 o.symm)
    · rw [l, l, l]
      exact push_injective pb _ (by
        rw [map_mul, push_secPull', push_secPull', push_secPull', o.lev_add, MonObj.comp_mul])
    · rw [l]
      exact push_injective pb _ (by
        rw [map_pow, map_one, push_secPull', ← MonObj.comp_pow, o.lev_tors, MonObj.comp_one])
    · simp only [l]
      obtain ⟨g₁, g₂, g₃⟩ := o.geom k (x ≫ f) β z (by rw [Category.assoc, hx]) hz
      refine ⟨fun a => Iff.trans ?_ (g₁ a), fun g hg => ?_, fun a b => ?_⟩
      · rw [← (push_injective pb (Over.mk x)).eq_iff, push_secPull, map_one]
        rfl
      · obtain ⟨a, ha⟩ := g₂ (pushHom pb (Over.mk x) g) (by
          have := congrArg (pushHom pb (Over.mk x)) hg
          rw [map_pow, map_one] at this
          exact this)
        exact ⟨a, push_injective pb _ ((push_secPull pb _ _).trans ha)⟩
      · exact (weilIs_grpPullback_of_comm S S' o.A A f φ _ _ hD (pull_isLB hP _) pb
          (diag_iso sq iso) (Over.mk x) M _ _ _ _ _
          (congrArg (fun q => q.left) (push_secPull pb (o.lev a) (Over.mk x)).symm)
          (congrArg (fun q => q.left) (push_secPull pb (o.lev b) (Over.mk x)).symm)).2 (g₃ a b)
  haveI := main.1.comm
  { A := A
    ab := main.1
    P := P
    isLB := hP
    rig₁ := main.2.1
    rig₂ := main.2.2.1
    symm := main.2.2.2.1
    lev := fun a => lv (red M a)
    lev_add := main.2.2.2.2.1
    lev_tors := main.2.2.2.2.2.1
    geom := main.2.2.2.2.2.2 }
end Along
section Clauses
variable {h M : ℕ} (p : ℕ) {B : Type} [CommRing B] {X : Scheme.{0}} {s : X ⟶ Sp B}
def PointsObj {ζ : B} (u : SiegPre h M ζ s) : Prop :=
  ∀ (C O : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C]
    [CommRing O] [IsLocalRing O] [Algebra O C], IsUnitBall O C → ‖(p : C)‖ < 1 →
    ∀ (β : B →+* O) (o : SiegPre h M ζ (spMap β)),
      (∃ o' : SiegPre h M ζ (spMap (algebraMap O C) ≫ spMap β), SiegPB o' o (spMap (algebraMap O C)) ∧ o'.Principal) →
      Out.RelAmple (Over.mk (pullback.snd o.A.hom (spMap (IsLocalRing.residue O))))
        (o.diag.pull (pullback.fst o.A.hom (spMap (IsLocalRing.residue O)))) →
      ∃ x : Sp O ⟶ X, x ≫ s = spMap β ∧ SiegPB o u x
def PointsTriple (ζ : Bˣ) (s : X ⟶ Sp B) (A : Over X) [GrpObj A] (P : LB (A ⊗ A).left)
    (lv : Std h M → (𝟙_ (Over X) ⟶ A)) : Prop :=
  ∀ (C : Type) [NormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C],
    ‖(p : C)‖ < 1 →
    ∀ (β : B →+* intRing C) (G : Over (Sp (intRing C))) [GrpObj G] (P' : LB (G ⊗ G).left)
      (lv' : Std h M → (𝟙_ (Over (Sp (intRing C))) ⟶ G)),
      IsSymmetricPair h G P' → IsLevel G lv' → IsSymplectic ζ (spMap β) G P' lv' →
      IsPrincipalAlong G P' (spMap (intRing C).subtype) →
      DiagAmpleAlong G P' (spMap (IsLocalRing.residue (intRing C))) →
      ∃ y : Sp (intRing C) ⟶ X, y ≫ s = spMap β ∧ IsPullbackTriple G P' lv' A P lv y
def UnramObj {ζ : B} (u : SiegPre h M ζ s) : Prop :=
  ∀ (k : Type) [Field k] (x : Sp (DualNumber k) ⟶ X) (o : SiegPre h M ζ (x ≫ s)),
    SiegPB o u x → SiegPB o u (constPt x) → x = constPt x
def UnramTriple (A : Over X) [GrpObj A] (P : LB (A ⊗ A).left) (lv : Std h M → (𝟙_ (Over X) ⟶ A)) : Prop :=
  ∀ (k : Type) [Field k] (x : Sp (DualNumber k) ⟶ X) (G : Over (Sp (DualNumber k))) [GrpObj G]
    (P' : LB (G ⊗ G).left) (lv' : Std h M → (𝟙_ (Over (Sp (DualNumber k))) ⟶ G)),
    P'.IsLB → IsPullbackTriple G P' lv' A P lv x → IsPullbackTriple G P' lv' A P lv (constPt x) → x = constPt x
def FamilyObj {ζ : B} (u : SiegPre h M ζ s) : Prop :=
  SmoothOfRelativeDimension (h * (h + 1) / 2) s ∧ QuasiCompact s ∧ u.Principal ∧ PointsObj p u ∧ UnramObj u
def FamilyTriple (ζ : Bˣ) (s : X ⟶ Sp B) (A : Over X) [GrpObj A] (P : LB (A ⊗ A).left)
    (lv : Std h M → (𝟙_ (Over X) ⟶ A)) : Prop :=
  SmoothOfRelativeDimension (h * (h + 1) / 2) s ∧ LocallyOfFiniteType s ∧ QuasiCompact s ∧
    IsSymmetricPair h A P ∧ IsPrincipal A P ∧ IsLevel A lv ∧ IsSymplectic ζ s A P lv ∧
    PointsTriple p ζ s A P lv ∧ UnramTriple A P lv
end Clauses
section Main
theorem zeta_pow_eq_one (p : ℕ) {M : ℕ} (hM : M ≠ 0) : zetaZP p M ^ M = 1 :=
  Subtype.ext (Complex.isPrimitiveRoot_exp M hM).pow_eq_one
def zetaZPUnit (p : ℕ) {M : ℕ} (hM : M ≠ 0) : (ZP p M)ˣ := Units.ofPowEqOne (zetaZP p M) M (zeta_pow_eq_one p hM) hM
variable {h p M : ℕ}
abbrev FamilyData (h p M : ℕ) : Type 1 :=
  Σ (X : Scheme.{0}) (_ : X ⟶ Sp (cycloLocal p M)) (A : Over X) (_ : GrpObj A),
    LB (A ⊗ A).left × (Std h M → (𝟙_ (Over X) ⟶ A))
def dataOf (hp : p.Prime) (F : SiegelFamily h p M) : FamilyData h p M :=
  ⟨F.X, F.s ≫ spMap (Subring.inclusion (zp_eq_cycloLocal hp M).ge), F.univ.A, F.univ.grp, F.univ.P, lvOf F.univ⟩
end Main
end GlobalTheory.SiegelTypings


