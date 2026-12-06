-- Prove2me | Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
-- name    : Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:30:27.827498+00:00
-- url     : https://prove2.me/theorems/e64358aa-f780-5ca2-8a10-43b34e8dd84f
-- title:
--   Exists Map Eq Of Pow Mul
-- statement:
--   Definitions and structural lemmas for Exists Map Eq Of Pow Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/ExistsMapEqOfPowMul.lean

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_09.hex_f1.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InstCommRingBcris
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Theorems.hex_0d.hex_91.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_algebraMap
import Theorems.hex_03.hex_3f.Thm_GroundTheory_PAdicHodge_ACris_iota_injective
import Theorems.hex_e3.hex_e2.Thm_GroundTheory_PAdicHodge_ACris_iota_periodT
import Theorems.hex_fe.hex_ea.Thm_GroundTheory_PAdicHodge_ACris_mem_algClInBCrisPlus
import Theorems.hex_ec.hex_72.Thm_GroundTheory_PAdicHodge_ACris_unramifiedClosure_le
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_6e.hex_e0.Thm_GroundTheory_PAdicHodge_algebraMap_tBdR_ne_zero
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_e5.hex_13.Thm_P2M_Formalism_Per6_Loc2_lift_mk__727f58f5637a
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.IsRegular.coe_basisOfIsAdmissible
attribute [local simp] GroundTheory.PAdicHodge.coe_toInvariantRing
attribute [local simp] GroundTheory.PAdicHodge.normTrace_zero
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867


set_option autoImplicit false
noncomputable section
namespace PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
section Abstract
theorem away_exists {A E : Type} [CommRing A] [CommRing E] {a : A} (F : Localization.Away a →+* E)
    (f : A →+* E) (h : ∀ x, F (algebraMap A (Localization.Away a) x) = f x)
    (y : Localization.Away a) : ∃ (k : ℕ) (x : A), f x = f a ^ k * F y := by
  obtain ⟨⟨x, ⟨_, k, rfl⟩⟩, e⟩ := IsLocalization.surj (Submonoid.powers a) y
  refine ⟨k, x, ?_⟩
  have h1 := congrArg F e
  rw [map_mul, h, h, map_pow] at h1
  rw [← h1, mul_comm]
variable {A : Type} [CommRing A] {a t : A}
theorem loc2_surj (x : Per6.Loc2 a t) : ∃ (m n : ℕ) (y : A),
    Per6.Loc2.mk₀ a t a ^ m * Per6.Loc2.mk₀ a t t ^ n * x = Per6.Loc2.mk₀ a t y := by
  obtain ⟨⟨z, ⟨_, n, rfl⟩⟩, hz⟩ := IsLocalization.surj
    (S := Localization.Away (algebraMap A (Localization.Away a) t))
    (Submonoid.powers (algebraMap A (Localization.Away a) t)) x
  obtain ⟨⟨y, ⟨_, m, rfl⟩⟩, hy⟩ := IsLocalization.surj (S := Localization.Away a)
    (Submonoid.powers a) z
  refine ⟨m, n, y, ?_⟩
  have h1 : x * Per6.Loc2.mk₁ a t (algebraMap A (Localization.Away a) t ^ n) =
      Per6.Loc2.mk₁ a t z := hz
  have h2 := congrArg (Per6.Loc2.mk₁ a t) hy
  simp only [map_mul, map_pow] at h1 h2
  have e : ∀ w, Per6.Loc2.mk₀ a t w = Per6.Loc2.mk₁ a t (algebraMap A (Localization.Away a) w) :=
    fun _ => rfl
  rw [e, e, e, ← h2, ← h1]
  ring
theorem loc2_lift_injective {E : Type} [CommRing E] (f : A →+* E) (ha : IsUnit (f a))
    (ht : IsUnit (f t)) (hf : Function.Injective f) :
    Function.Injective (Per6.Loc2.lift f ha ht) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨m, n, y, h⟩ := loc2_surj x
  have h1 := congrArg (Per6.Loc2.lift f ha ht) h
  rw [map_mul, hx, mul_zero, Per6.Loc2.lift_mk₀] at h1
  have hy : y = 0 := hf (h1.symm.trans (map_zero f).symm)
  rw [hy, map_zero] at h
  exact (((Per6.Loc2.isUnit_left a t).pow m).mul
    ((Per6.Loc2.isUnit_right a t).pow n)).mul_right_eq_zero.1 h
def IsFrac {B : Type} [CommRing B] (f : A →+* B) (a t : A) : Prop :=
  IsUnit (f a) ∧ IsUnit (f t) ∧ ∀ x : B, ∃ (m n : ℕ) (y : A), f a ^ m * f t ^ n * x = f y
theorem loc2_isFrac : IsFrac (Per6.Loc2.mk₀ a t) a t :=
  ⟨Per6.Loc2.isUnit_left a t, Per6.Loc2.isUnit_right a t, loc2_surj⟩
def liftF {E : Type} [Field E] (f : A →+* E) (ha : f a ≠ 0) (ht : f t ≠ 0) : Per6.Loc2 a t →+* E :=
  Per6.Loc2.lift f (isUnit_iff_ne_zero.2 ha) (isUnit_iff_ne_zero.2 ht)
theorem liftF_comp {E : Type} [Field E] (f : A →+* E) (ha : f a ≠ 0) (ht : f t ≠ 0) :
    (liftF f ha ht).comp (Per6.Loc2.mk₀ a t) = f :=
  RingHom.ext (Per6.Loc2.lift_mk₀ f (isUnit_iff_ne_zero.2 ha) (isUnit_iff_ne_zero.2 ht))
def Fac {B E : Type} [CommRing B] [Field E] (F : B →+* E) (f : A →+* B) (g : A →+* E) : Prop :=
  ∀ x, F (f x) = g x
theorem liftF_fac {E : Type} [Field E] (f : A →+* E) (ha : f a ≠ 0) (ht : f t ≠ 0) :
    Fac (liftF f ha ht) (Per6.Loc2.mk₀ a t) f :=
  RingHom.congr_fun (liftF_comp f ha ht)
def Inj {B E : Type} [CommRing B] [Field E] (f : B →+* E) : Prop := Function.Injective f
theorem liftF_inj {E : Type} [Field E] (f : A →+* E) (ha : f a ≠ 0) (ht : f t ≠ 0)
    (hf : Function.Injective f) : Inj (liftF f ha ht) :=
  loc2_lift_injective f _ _ hf
def pullHom {B C E : Type} [CommRing B] [Field C] [Field E] (ι : B →+* E)
    (hι : Function.Injective ι) (f : C →+* E) (hf : ∀ c, ∃ b, ι b = f c) : C →+* B where
  toFun c := (hf c).choose
  map_one' := hι (by rw [(hf _).choose_spec, map_one, map_one])
  map_mul' x y := hι (by
    rw [map_mul ι, (hf _).choose_spec, (hf _).choose_spec, (hf _).choose_spec, map_mul])
  map_zero' := hι (by rw [(hf _).choose_spec, map_zero, map_zero])
  map_add' x y := hι (by
    rw [map_add ι, (hf _).choose_spec, (hf _).choose_spec, (hf _).choose_spec, map_add])
theorem exists_map_eq_of_pow_mul {B E : Type} [CommRing B] [Field E] (ι : B →+* E) {u b : B}
    (hu : IsUnit u) {k : ℕ} {z : E} (h : ι b = ι u ^ k * z) : ∃ x, ι x = z :=
  ⟨↑(hu.unit⁻¹) ^ k * b, by
    rw [map_mul, h, map_pow, ← mul_assoc, ← mul_pow, ← map_mul, IsUnit.val_inv_mul, map_one, one_pow,
      one_mul]⟩
end Abstract
variable (l : ℕ) [Fact l.Prime]
local notation "Acris" => ACris.ACris ℂ_[l] l
def cD : Acris →+* Per6.BdR l := (algebraMap (Per6.BdRp l) (Per6.BdR l)).comp (ACris.iota ℂ_[l] l)
theorem cD_injective : Function.Injective (cD l) :=
  (IsPerfectoidField.algebraMap_bDeRham_injective (K := ℂ_[l]) (p := l)).comp
    (ACris.iota_injective (K := ℂ_[l]) (p := l))
theorem cD_l_ne_zero : cD l (l : Acris) ≠ 0 := by
  intro h
  have h1 : (l : Acris) = 0 := cD_injective l (h.trans (map_zero _).symm)
  have h2 := congrArg (ACris.iota ℂ_[l] l) h1
  rw [map_natCast, map_zero] at h2
  exact (IsPerfectoidField.isUnit_natCast_p_bDeRhamPlus (K := ℂ_[l]) l).ne_zero h2
theorem cD_tA : cD l (Per6.tA l) = algebraMap (Per6.BdRp l) (Per6.BdR l) (tBdR l) :=
  congrArg (algebraMap (Per6.BdRp l) (Per6.BdR l)) (ACris.iota_periodT (untilt_epsilon (p := l)))
theorem cD_tA_ne_zero : cD l (Per6.tA l) ≠ 0 := by
  rw [cD_tA]
  exact algebraMap_tBdR_ne_zero
def ιCD : Per6.Bcris l →+* Per6.BdR l := liftF (cD l) (cD_l_ne_zero l) (cD_tA_ne_zero l)
theorem ιCD_fac : Fac (ιCD l) (Per6.cB l) (cD l) := liftF_fac _ _ _
variable {l} in
theorem ιCD_cB (x : Acris) : ιCD l (Per6.cB l x) = cD l x := ιCD_fac l x
variable {l} in
theorem cD_apply (x : Acris) :
    cD l x = algebraMap (Per6.BdRp l) (Per6.BdR l) (ACris.iota ℂ_[l] l x) := rfl
theorem ιCD_inj : Inj (ιCD l) :=
  liftF_inj _ _ _ (cD_injective l)
variable {l} in
theorem ιCD_injective : Function.Injective (ιCD l) := ιCD_inj l
theorem cB_isFrac : IsFrac (Per6.cB l) (l : Acris) (Per6.tA l) := loc2_isFrac
theorem isUnit_cB_l : IsUnit (Per6.cB l (l : Acris)) := (cB_isFrac l).1
theorem kur_eq : MaximalUnramifiedExtension l = unramifiedClosure l := by
  unfold MaximalUnramifiedExtension unramifiedClosure primeToPRoots
  congr 1
  ext x
  refine exists_congr fun m => and_congr_right fun _ => and_congr_left fun _ => ?_
  rw [Nat.coprime_comm, (Fact.out : l.Prime).coprime_iff_not_dvd]
def oD : Om l →+* Per6.BdR l := algClToBdRField l
variable {l} in

theorem exists_iota_eq (y : ACris.BCrisPlus ℂ_[l] l) : ∃ (k : ℕ) (a : Acris),
    ACris.iota ℂ_[l] l a = ACris.iota ℂ_[l] l (l : Acris) ^ k * ACris.iotaPlus ℂ_[l] l y :=
  away_exists (ACris.iotaPlus ℂ_[l] l) (ACris.iota ℂ_[l] l) ACris.iotaPlus_algebraMap y
variable {l} in
theorem exists_ιCD_eq_iotaPlus (y : ACris.BCrisPlus ℂ_[l] l) :
    ∃ b, ιCD l b = algebraMap (Per6.BdRp l) (Per6.BdR l) (ACris.iotaPlus ℂ_[l] l y) := by
  obtain ⟨k, a, h⟩ := exists_iota_eq y
  have e : cD l a = cD l (l : Acris) ^ k *
      algebraMap (Per6.BdRp l) (Per6.BdR l) (ACris.iotaPlus ℂ_[l] l y) := by
    rw [cD_apply, cD_apply, h, map_mul, map_pow]
  rw [← ιCD_cB, ← ιCD_cB] at e
  exact exists_map_eq_of_pow_mul (ιCD l) (isUnit_cB_l l) e
theorem exists_ιCD_eq (c : ↥(MaximalUnramifiedExtension l)) : ∃ b, ιCD l b = ((oD l).comp (algebraMap ↥(MaximalUnramifiedExtension l) (Om l))) c := by
  obtain ⟨y, hy⟩ := (ACris.mem_algClInBCrisPlus (p := l)).1
    (ACris.unramifiedClosure_le ((kur_eq l).le c.2))
  obtain ⟨b, hb⟩ := exists_ιCD_eq_iotaPlus y
  exact ⟨b, hb.trans (congrArg (algebraMap (Per6.BdRp l) (Per6.BdR l)) hy)⟩
def uB : ↥(MaximalUnramifiedExtension l) →+* Per6.Bcris l :=
  pullHom (ιCD l) ιCD_injective ((oD l).comp (algebraMap ↥(MaximalUnramifiedExtension l) (Om l))) (exists_ιCD_eq l)
def qB : ℚ_[l] →+* Per6.Bcris l := (uB l).comp (algebraMap ℚ_[l] ↥(MaximalUnramifiedExtension l))
def tB : Per6.Bcris l := Per6.cB l (Per6.tA l)
def toBotHom : GQ l →* (Om l ≃ₐ[(⊥ : IntermediateField ℚ_[l] (Om l))] Om l) where
  toFun := Per6.toBot
  map_one' := AlgEquiv.ext fun _ => rfl
  map_mul' _ _ := AlgEquiv.ext fun _ => rfl
def χQ : GQ l →* ℚ_[l]ˣ :=
  (Units.map (PadicInt.Coe.ringHom (p := l)).toMonoidHom).comp ((cycloChar ⊥).comp (toBotHom l))
def actC : GQ l →* (ℂ_[l] ≃+* ℂ_[l]) := (galCpHom (K := ⊥)).comp (toBotHom l)
def tiltInv : PreTilt ↥(normInteger ℂ_[l]) l →+* OCb l :=
  Perfection.map l (Per6.modPEquiv l).symm.toRingHom
theorem tiltMap_tiltInv (x : PreTilt ↥(normInteger ℂ_[l]) l) : Per6.tiltMap l (tiltInv l x) = x :=
  Perfection.ext fun _ => (Per6.modPEquiv l).apply_symm_apply _
theorem tiltInv_tiltMap (x : OCb l) : tiltInv l (Per6.tiltMap l x) = x :=
  Perfection.ext fun _ => (Per6.modPEquiv l).symm_apply_apply _
def tiltEquiv : OCb l ≃+* PreTilt ↥(normInteger ℂ_[l]) l :=
  RingEquiv.ofRingHom (Per6.tiltMap l) (tiltInv l) (RingHom.ext (tiltMap_tiltInv l))
    (RingHom.ext (tiltInv_tiltMap l))
variable {l} in

def galT (g : GQ l) : OCb l →+* OCb l :=
  (tiltInv l).comp ((preTiltMap l (galCp (Per6.toBot g) : ℂ_[l] →+* ℂ_[l])
    (AInf.norm_galCp_toRingHom (Per6.toBot g))).comp (Per6.tiltMap l))
def ζO (n : ℕ) : OC l := (Per6.intEquiv l).symm (rootSeqInt l n)
def εO : OCb l := tiltInv l (epsilon l)
end PositivityTheory.LocInh


