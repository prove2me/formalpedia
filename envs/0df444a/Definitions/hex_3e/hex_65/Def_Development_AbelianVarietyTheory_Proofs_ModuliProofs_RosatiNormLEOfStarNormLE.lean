-- Prove2me | Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RosatiNormLEOfStarNormLE
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_RosatiNormLEOfStarNormLE
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T09:53:20.604346+00:00
-- url     : https://prove2.me/theorems/3e6529d5-4423-5549-a5e8-6240f73ac7d2
-- title:
--   Rosati Norm LEOf Star Norm LE
-- statement:
--   Definitions and structural lemmas for Rosati Norm LEOf Star Norm LE, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/RosatiNormLEOfStarNormLE.lean

import Mathlib
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_32.hex_2b.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_FirstOrderRigidityLevel
import Definitions.hex_9c.hex_37.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ThetaPtSupportMeetsEveryCoset
import Definitions.hex_8b.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_LevelBasisEqOfSameThetaPt
import Definitions.hex_a7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaConstantsUniqueUpToUnit
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_0d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsIsSymplecticFamilySpan
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_RosatiAdjOfPoints
import Definitions.hex_67.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TracePowerSumModEq
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_7f.hex_2a.Thm_GlobalTheory_CechPic_cls_linComb
import Theorems.hex_df.hex_93.Thm_GlobalTheory_CechPic_lam_comm
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_4c.hex_95.Thm_GlobalTheory_CechPic_pull_lam
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_09.hex_c2.Thm_GlobalTheory_IntAct_rosatiAdj_id
import Theorems.hex_fc.hex_be.Thm_GlobalTheory_IntAct_rosatiAdj_inv
import Theorems.hex_3e.hex_92.Thm_GlobalTheory_IntAct_rosatiAdj_one
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_79.hex_5d.Thm_GlobalTheory_ThetaCoord_char_ext
import Theorems.hex_61.hex_dc.Thm_GlobalTheory_ThetaCoord_lab_add
import Theorems.hex_0b.hex_d6.Thm_GlobalTheory_ThetaCoord_lab_single
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_38.hex_79.Thm_GlobalTheory_rosatiAdj_mul
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.Published
def EndCharPolySt : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (P : PolAV (Sp K)) (ψ : P.A ⟶ P.A), IsMonHom ψ →
    ∃ χ : Polynomial ℤ, χ.Monic ∧ χ.natDegree = 2 * P.g ∧ ∀ l r : ℕ, l.Prime → (l : K) ≠ 0 →
      ∀ y : Fin (2 * P.g) → (baseOver (Sp K) ⟶ P.A), (∀ i, y i ^ l ^ r = 1) →
        (∀ z : baseOver (Sp K) ⟶ P.A, z ^ l ^ r = 1 → ∃ c : Fin (2 * P.g) → ℕ, linComb y c = z) →
        ∀ B : Matrix (Fin (2 * P.g)) (Fin (2 * P.g)) (ZMod (l ^ r)),
          (∀ i, y i ≫ ψ = linComb y fun k => (B k i).val) → B.charpoly = χ.map (Int.castRingHom (ZMod (l ^ r)))
def RosatiPositiveSt : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (P : PolAV (Sp K)) (φ φ' : P.A ⟶ P.A), IsMonHom φ → IsMonHom φ' →
    RosatiAdj P.A P.L φ φ' → φ ≠ 1 → ∀ t : ℤ, IndefiniteRowSideFullHecke.FirstOrderRigidityLevel.HasTrace P (φ' ≫ φ) t → 0 < t
end GlobalTheory.Published
namespace GlobalTheory.ThetaDetCompare
open GlobalTheory.IndefiniteRowSideFullHecke
section AdjRing
open CechPic MulOpposite
variable {K : Type} [Field K] {P : PolAV (Sp K)}
theorem rosatiAdj_iff_lam {f g : P.A ⟶ P.A} : RosatiAdj P.A P.L f g ↔ ∀ (T : Over (Sp K)) (x y : T ⟶ P.A),
    lam (cls P.L P.isLB) (x ≫ f) y = lam (cls P.L P.isLB) x (y ≫ g) := by
  have e : ∀ u v : P.A ⊗ P.A ⟶ P.A, padd P.A u v = u * v := fun _ _ => rfl
  have key : ∑ i, rosatiε i • pull (rosatiφ P.A f g i) (cls P.L P.isLB) =
      lam (cls P.L P.isLB) (fst _ _ ≫ f) (snd _ _) - lam (cls P.L P.isLB) (fst _ _) (snd P.A P.A ≫ g) := by
    simp only [Fin.sum_univ_succ, rosatiφ, rosatiε, Matrix.cons_val_zero, Matrix.cons_val_succ, e, Fin.sum_univ_zero,
      lam]
    module
  have key' : ∀ {Y : Scheme.{0}} (q : Y ⟶ (P.A ⊗ P.A).left),
      cls (LB.LinComb P.L (fun i => q ≫ rosatiφ P.A f g i) rosatiε) (LB.isLB_linComb P.isLB _ _) =
        pull q (∑ i, rosatiε i • pull (rosatiφ P.A f g i) (cls P.L P.isLB)) := fun q => by
    rw [cls_linComb P.isLB]
    simp only [map_sum, map_zsmul, pull_comp]
  refine ⟨fun h T x y => ?_, fun h s => ⟨⊤, trivial, (cls_eq_zero_iff (LB.isLB_linComb P.isLB _ _)).1 ?_⟩⟩
  · obtain ⟨U, hU, ht⟩ := h (default : PrimeSpectrum K)
    obtain rfl : U = ⊤ := top_unique fun y _ => by
      obtain rfl : y = (default : PrimeSpectrum K) := Subsingleton.elim (α := PrimeSpectrum K) _ _
      exact hU
    have : IsIso ((P.A ⊗ P.A).hom ⁻¹ᵁ ⊤).ι := inferInstanceAs (IsIso ((P.A ⊗ P.A).left.topIso).hom)
    have h₁ := congrArg (pull ((lift x y).left ≫ inv ((P.A ⊗ P.A).hom ⁻¹ᵁ ⊤).ι))
      ((key' _).symm.trans ((cls_eq_zero_iff (LB.isLB_linComb P.isLB _ _)).2 ht))
    rw [← pull_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id, key, map_sub, pull_lam, pull_lam,
      map_zero, lift_fst_assoc, lift_snd_assoc, lift_fst, lift_snd] at h₁
    exact sub_eq_zero.1 h₁
  · rw [key', key, h, sub_self, map_zero]
theorem rosatiAdj_symm {f g : P.A ⟶ P.A} (h : RosatiAdj P.A P.L f g) : RosatiAdj P.A P.L g f := by
  have := P.isAb.comm
  refine rosatiAdj_iff_lam.2 fun T x y => ?_
  rw [lam_comm, ← rosatiAdj_iff_lam.1 h, lam_comm]
theorem rosatiAdj_comp {f g f' g' : P.A ⟶ P.A} (h : RosatiAdj P.A P.L f g) (h' : RosatiAdj P.A P.L f' g') :
    RosatiAdj P.A P.L (f ≫ f') (g' ≫ g) := by
  refine rosatiAdj_iff_lam.2 fun T x y => ?_
  rw [← Category.assoc, rosatiAdj_iff_lam.1 h', rosatiAdj_iff_lam.1 h, Category.assoc]
def evId (e : AddMonoid.End (Additive (P.A ⟶ P.A))) : P.A ⟶ P.A := (e (Additive.ofMul (𝟙 _))).toMul
structure IsEnd (e : AddMonoid.End (Additive (P.A ⟶ P.A))) : Prop where
  hom : IsMonHom (evId e)
  eq : ∀ x, (e x).toMul = x.toMul ≫ evId e
variable (P) in

def endRing : Subring (AddMonoid.End (Additive (P.A ⟶ P.A))) where
  carrier := {e | IsEnd e}
  mul_mem' {a b} ha hb := by
    have := ha.hom; have := hb.hom
    have e : evId (a * b) = evId b ≫ evId a := ha.eq _
    refine ⟨by rw [e]; infer_instance, fun x => ?_⟩
    rw [e, ← Category.assoc, ← hb.eq]
    exact ha.eq _
  one_mem' := ⟨inferInstanceAs (IsMonHom (𝟙 _)), fun x => (Category.comp_id x.toMul).symm⟩
  add_mem' {a b} ha hb := by
    have := ha.hom; have := hb.hom
    have e : evId (a + b) = evId a * evId b := rfl
    refine ⟨by rw [e]; exact Serre.isMonHom_mul _ _, fun x => ?_⟩
    rw [e, MonObj.comp_mul, ← ha.eq, ← hb.eq]
    rfl
  zero_mem' := ⟨Serre.isMonHom_one, fun x => (MonObj.comp_one x.toMul).symm⟩
  neg_mem' {a} ha := by
    have := ha.hom
    have e : evId (-a) = (evId a)⁻¹ := rfl
    refine ⟨by rw [e]; infer_instance, fun x => ?_⟩
    rw [e, GrpObj.comp_inv, ← ha.eq]
    rfl
variable (P) in

def endAct : RingAct P.A (endRing P) where
  act e := evId e.1
  hom e := IsEnd.hom e.2
  map_one := rfl
  map_mul a _ := IsEnd.eq a.2 _
  map_add _ _ := rfl
variable (P) in

def adjRing (hc : CubeSt) : Subring (endRing P × (endRing P)ᵐᵒᵖ) where
  carrier := {a | RosatiAdj P.A P.L ((endAct P).act a.1) ((endAct P).act a.2.unop)}
  mul_mem' {a b} ha hb := by
    change RosatiAdj P.A P.L ((endAct P).act (a.1 * b.1)) ((endAct P).act (b.2.unop * a.2.unop))
    rw [RingAct.map_mul, RingAct.map_mul]
    exact rosatiAdj_comp hb ha
  one_mem' := IntAct.rosatiAdj_id P.isLB
  add_mem' {a b} ha hb := by
    obtain ⟨r, hr⟩ := P.rigid
    obtain ⟨c⟩ := (hc _ P ⟨P.L, r, P.isLB, hr⟩ rfl).1
    exact rosatiAdj_mul _ P.A ⟨P.L, r, P.isLB, hr⟩ c _ _ _ _ ha hb
  zero_mem' := IntAct.rosatiAdj_one P.isLB
  neg_mem' {a} ha := by
    have h := rosatiAdj_comp ha (IntAct.rosatiAdj_inv P.isLB P.sym)
    have := (endAct P).hom a.2.unop
    rwa [GrpObj.comp_inv, GrpObj.inv_comp, Category.comp_id, Category.id_comp] at h
instance (hc : CubeSt) : StarRing (adjRing P hc) where
  star a := ⟨(a.1.2.unop, op a.1.1), rosatiAdj_symm a.2⟩
  star_involutive _ := rfl
  star_mul _ _ := rfl
  star_add _ _ := rfl
variable (P) in

def adjAct (hc : CubeSt) : P.OAct (adjRing P hc) where
  act a := (endAct P).act a.1.1
  hom _ := (endAct P).hom _
  map_one := rfl
  map_mul _ _ := (endAct P).map_mul _ _
  map_add _ _ := rfl
  rosati a := a.2
def comapOAct {O O' : Type} [Ring O] [StarRing O] [Ring O'] [StarRing O'] (ρ : P.OAct O) (φ : O' →+* O)
    (h : ∀ a, φ (star a) = star (φ a)) : P.OAct O' where
  act a := ρ.act (φ a)
  hom _ := ρ.hom _
  map_one := by rw [map_one, ρ.map_one]
  map_mul a b := by rw [map_mul, ρ.map_mul]
  map_add a b := by rw [map_add, ρ.map_add]
  rosati a := by rw [h]; exact ρ.rosati _
end AdjRing
section Trace
open ThetaCoord
variable {K : Type} [Field K] {P : PolAV (Sp K)} {M : ℕ} {y : Fin (2 * P.g) → (baseOver (Sp K) ⟶ P.A)}
  {O : Type} [Ring O]
def Frame (P : PolAV (Sp K)) (M : ℕ) (y : Fin (2 * P.g) → (baseOver (Sp K) ⟶ P.A)) : Prop :=
  (∀ i, y i ^ M = 1) ∧ ∀ z : baseOver (Sp K) ⟶ P.A, z ^ M = 1 → ∃ c : Fin (2 * P.g) → ℕ, linComb y c = z
def Rep (y : Fin (2 * P.g) → (baseOver (Sp K) ⟶ P.A)) (ψ : P.A ⟶ P.A)
    (B : Matrix (Fin (2 * P.g)) (Fin (2 * P.g)) (ZMod M)) : Prop :=
  ∀ i, y i ≫ ψ = lab y fun k => B k i
def repRing [NeZero M] (ρ : RingAct P.A O) (h : ∀ i, y i ^ M = 1) :
    Subring (O × Matrix (Fin (2 * P.g)) (Fin (2 * P.g)) (ZMod M)) :=
  have := P.isAb.comm
  let F (x : baseOver (Sp K) ⟶ P.A) : O →+ Additive (baseOver (Sp K) ⟶ P.A) :=
    AddMonoidHom.mk' (fun a => Additive.ofMul (x ≫ ρ.act a)) fun a b =>
      (congrArg (x ≫ ·) (ρ.map_add a b)).trans (MonObj.comp_mul x _ _)
  let G : (Fin (2 * P.g) → ZMod M) →+ Additive (baseOver (Sp K) ⟶ P.A) :=
    AddMonoidHom.mk' (fun c => Additive.ofMul (lab y c)) (lab_add h)
  { carrier := {x | Rep y (ρ.act x.1) x.2}
    mul_mem' := fun {a b} ha hb i => by
      have := ρ.hom a.1
      rw [Prod.fst_mul, ρ.map_mul, ← Category.assoc, hb i]
      exact char_ext (fun c => lab y c ≫ ρ.act a.1) (fun c => lab y (a.2.mulVec c))
        (fun c d => by rw [lab_add h, MonObj.mul_comp]) (fun c d => by rw [Matrix.mulVec_add, lab_add h])
        (fun j => by rw [lab_single h, Matrix.mulVec_single_one]; exact ha j) _
    one_mem' := fun i => by
      rw [Prod.fst_one, ρ.map_one, Category.comp_id, ← lab_single h i]
      exact congrArg _ (funext fun k => by simp [Matrix.one_apply, Pi.single_apply])
    add_mem' := fun {a b} ha hb i => (map_add (F (y i)) a.1 b.1).trans
      ((congrArg₂ (· * ·) (ha i) (hb i)).trans (map_add G _ _).symm)
    zero_mem' := fun i => (map_zero (F (y i))).trans (map_zero G).symm
    neg_mem' := fun {a} ha i => (map_neg (F (y i)) a.1).trans ((congrArg (·⁻¹) (ha i)).trans (map_neg G _).symm) }
variable [IsAlgClosed K]
end Trace
section Positive
variable {K : Type} [Field K] [IsAlgClosed K] {P : PolAV (Sp K)} {O : Type} [Ring O] [StarRing O]
end Positive
end GlobalTheory.ThetaDetCompare


