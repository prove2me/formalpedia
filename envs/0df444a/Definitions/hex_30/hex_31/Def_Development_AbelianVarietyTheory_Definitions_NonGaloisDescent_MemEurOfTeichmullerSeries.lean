-- Prove2me | Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T22:58:36.154606+00:00
-- url     : https://prove2.me/theorems/3031cb32-3b52-518b-b58d-bed947da0713
-- title:
--   Mem Eur Of Teichmuller Series
-- statement:
--   Definitions and structural lemmas for Mem Eur Of Teichmuller Series, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MemEurOfTeichmullerSeries.lean

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_1c.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CyclotomicFrobeniusPowerSeriesXEqMulQuotient
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Theorems.hex_de.hex_c7.Thm_GlobalTheory_AdicMaps_padicMap_alg
import Theorems.hex_5c.hex_66.Thm_GlobalTheory_Fon_EE_dense
import Theorems.hex_4a.hex_8d.Thm_GlobalTheory_Fon_gam_l
import Theorems.hex_02.hex_fb.Thm_P2M_GlobalTheory_Fon_EE_isUnit___5bd346588a59
import Theorems.hex_8a.hex_b5.Thm_PadicMapAlgebra_Bridge_AdicMaps_padicMap_alg
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct
namespace GlobalTheory.Cyc
variable (l : ℕ) [Fact l.Prime]
section Rings₀
variable (O : Type) [CommRing O] [Algebra ℤ_[l] O]
def cyc (c : ℤ_[l]) : PowerSeries O :=
  PowerSeries.map (algebraMap ℤ_[l] O) (PowerSeries.binomialSeries ℤ_[l] c) - 1
theorem cyc_const (c : ℤ_[l]) : PowerSeries.constantCoeff (cyc l O c) = 0 := by
  rw [cyc, map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.binomialSeries_coeff]
  simp
def act (c : ℤ_[l]) : PowerSeries O →ₐ[O] PowerSeries O :=
  PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' (cyc_const l O c))
def phi : PowerSeries O →ₐ[O] PowerSeries O := act l O (l : ℤ_[l])
def XX (s : ℕ) : PowerSeries O := (1 + PowerSeries.X) ^ l ^ (s - 1) - 1
def QQ (s : ℕ) : PowerSeries O := ∑ k ∈ Finset.range l, (1 + XX l O s) ^ k
namespace Series
theorem cyc_eq (c : ℤ_[l]) : cyc l O c = PowerSeries.binomialSeries O c - 1 := by
  rw [cyc, Fon.map_binomialSeries _ (fun _ => rfl)]
theorem act_X (c : ℤ_[l]) : act l O c PowerSeries.X = cyc l O c := PowerSeries.substAlgHom_X _
theorem act_eq (c : ℤ_[l]) : act l O c = Fon.gam O c :=
  Fon.algHom_ext_X (by rw [act_X, cyc_eq, Fon.gam_X]) (by rw [act_X, cyc_const])
theorem phi_eq : phi l O = Fon.phi0 l O := by rw [phi, act_eq, Fon.gam_l]
theorem act_act (c c' : ℤ_[l]) (a : PowerSeries O) : act l O c (act l O c' a) = act l O (c * c') a := by
  simp only [act_eq, Fon.gam_mul]
theorem act_one (a : PowerSeries O) : act l O 1 a = a := by rw [act_eq, Fon.gam_one]
theorem phi_X : phi l O PowerSeries.X = (1 + PowerSeries.X) ^ l - 1 := by rw [phi_eq, Fon.cyclotomicFrobeniusPowerSeries_X]
theorem act_X_unit (c : ℤ_[l]ˣ) : ∃ v, IsUnit v ∧ act l O c PowerSeries.X = PowerSeries.X * v :=
  ⟨_, Fon.isUnit_vser O c, by rw [act_eq, Fon.gam_X_eq]⟩
theorem phi_X_mod : ∃ r, phi l O PowerSeries.X = PowerSeries.X ^ l + (l : PowerSeries O) * r := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq (Fact.out : l.Prime) (1 : PowerSeries O) PowerSeries.X
  exact ⟨PowerSeries.X * r, by rw [phi_X, hr]; ring⟩
end Series
def EE (n : ℕ) : Type :=
  AdicCompletion (Ideal.span {((l : ℕ) : Localization.Away (letπ : LetA O n))})
    (Localization.Away (letπ : LetA O n))
instance (n : ℕ) : CommRing (EE l O n) :=
  inferInstanceAs (CommRing (AdicCompletion (Ideal.span {((l : ℕ) : Localization.Away (letπ : LetA O n))})
    (Localization.Away (letπ : LetA O n))))
instance (n : ℕ) : Algebra (Localization.Away (letπ : LetA O n)) (EE l O n) :=
  inferInstanceAs (Algebra (Localization.Away (letπ : LetA O n))
    (AdicCompletion (Ideal.span {((l : ℕ) : Localization.Away (letπ : LetA O n))})
      (Localization.Away (letπ : LetA O n))))
def toEE (n : ℕ) : LetA O n →+* EE l O n :=
  (algebraMap (Localization.Away (letπ : LetA O n)) (EE l O n)).comp (algebraMap (LetA O n) _)
instance (n : ℕ) : Algebra (LetA O n) (EE l O n) := (toEE l O n).toAlgebra
instance (n : ℕ) : Algebra O (EE l O n) := ((toEE l O n).comp (algebraMap O (LetA O n))).toAlgebra
instance (n : ℕ) : IsScalarTower O (LetA O n) (EE l O n) := IsScalarTower.of_algebraMap_eq fun _ => rfl
namespace Completion
open Series
variable (n : ℕ)
theorem dvd_iff_eval (S : Type) [CommRing S] (k : ℕ) (x : AdicCompletion (Ideal.span {(l : S)}) S) : (l : AdicCompletion (Ideal.span {(l : S)}) S) ^ k ∣ x ↔
    AdicCompletion.eval (Ideal.span {(l : S)}) S k x = 0 := by
  rw [← LinearMap.mem_ker, ← AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _),
    Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, trivial, by rw [Algebra.smul_def, map_pow, map_natCast]⟩
  · rintro ⟨z, -, rfl⟩
    exact ⟨z, by rw [Algebra.smul_def, map_pow, map_natCast]⟩
omit [Algebra ℤ_[l] O] in

theorem isUnit_toEE_π : IsUnit (toEE l O n letπ) :=
  (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (letπ : LetA O n)) letπ).map
    (algebraMap _ (EE l O n))
instance lComplete_EE : Fon.LComplete l (EE l O n) := by
  have h := (IsAdicComplete.map_algebraMap_iff (S := AdicCompletion (Ideal.span {(l : Localization.Away (letπ : LetA O n))}) (Localization.Away (letπ : LetA O n)))
    (Ideal.span {(l : Localization.Away (letπ : LetA O n))})
    (AdicCompletion (Ideal.span {(l : Localization.Away (letπ : LetA O n))}) (Localization.Away (letπ : LetA O n)))).2
    (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _))
  rwa [Ideal.map_span, Set.image_singleton, map_natCast] at h
variable {l O n}
omit [Algebra ℤ_[l] O] in

theorem EE_dense (x : EE l O n) (k : ℕ) :
    ∃ (a : LetA O n) (m : ℕ), (l : EE l O n) ^ k ∣ x * toEE l O n (letπ ^ m) - toEE l O n a := by
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _
    (AdicCompletion.eval (Ideal.span {(l : Localization.Away (letπ : LetA O n))}) _ k x)
  have h1 : (l : EE l O n) ^ k ∣ x - algebraMap _ (EE l O n) y := by
    refine (dvd_iff_eval l _ k _).2 ?_
    erw [map_sub, ← hy]
    exact sub_self _
  obtain ⟨⟨a, _, m, rfl⟩, h⟩ := IsLocalization.surj (Submonoid.powers (letπ : LetA O n)) y
  refine ⟨a, m, ?_⟩
  simp only [toEE, RingHom.comp_apply]
  rw [← h, map_mul, ← sub_mul]
  exact h1.mul_right _
omit [Algebra ℤ_[l] O] in

theorem EE_hom_ext {B : Type} [CommRing B] [IsHausdorff (Ideal.span {(l : B)}) B]
    {f g : EE l O n →+* B} (h : ∀ a, f (toEE l O n a) = g (toEE l O n a)) : f = g := by
  ext x
  rw [← sub_eq_zero]
  refine Fon.eq_zero_of_l_pow_dvd (l := l) _ fun k => ?_
  obtain ⟨a, m, z, hz⟩ := EE_dense x k
  have hu : IsUnit (f (toEE l O n (letπ ^ m))) := by
    rw [map_pow]; exact ((isUnit_toEE_π l O n).pow m).map f
  have h1 := congrArg f hz
  have h2 := congrArg g hz
  simp only [map_sub, map_mul f, map_mul g, map_pow f, map_pow g, map_natCast, ← h] at h1 h2
  rw [← hu.dvd_mul_right]
  exact ⟨f z - g z, by linear_combination h1 - h2⟩
def liftEE {B : Type} [CommRing B] [Fon.LComplete l B] (f : LetA O n →+* B) (hf : IsUnit (f letπ)) :
    EE l O n →+* B :=
  ((AdicCompletion.ofAlgEquiv (Ideal.span {(l : B)})).symm : _ →+* B).comp
    (GlobalTheory.AdicMaps.padicMap l (IsLocalization.Away.lift (S := Localization.Away (letπ : LetA O n)) letπ hf))
omit [Algebra ℤ_[l] O] in

@[simp] theorem liftEE_toEE {B : Type} [CommRing B] [Fon.LComplete l B] (f : LetA O n →+* B)
    (hf : IsUnit (f letπ)) (a : LetA O n) : liftEE (l := l) f hf (toEE l O n a) = f a := by
  have h := GlobalTheory.AdicMaps.padicMap_alg l
    (IsLocalization.Away.lift (S := Localization.Away (letπ : LetA O n)) letπ hf) (algebraMap _ _ a)
  rw [IsLocalization.Away.lift_eq] at h
  exact (congrArg (AdicCompletion.ofAlgEquiv (Ideal.span {(l : B)})).symm h).trans
    ((AdicCompletion.ofAlgEquiv (Ideal.span {(l : B)})).symm.commutes _)
def extEE (f : LetA O n →ₐ[O] LetA O n) (hf : IsUnit (toEE l O n (f letπ))) : EE l O n →ₐ[O] EE l O n where
  toRingHom := liftEE ((toEE l O n).comp (f : LetA O n →+* LetA O n)) hf
  commutes' r := (liftEE_toEE _ hf (algebraMap O (LetA O n) r)).trans
    (congrArg (toEE l O n) (f.commutes r))
omit [Algebra ℤ_[l] O] in

@[simp] theorem extEE_toEE (f : LetA O n →ₐ[O] LetA O n) (hf : IsUnit (toEE l O n (f letπ))) (a : LetA O n) :
    extEE f hf (toEE l O n a) = toEE l O n (f a) := liftEE_toEE _ hf a
variable (l O n)
def phiEE : EE l O n →ₐ[O] EE l O n :=
  extEE (letφ (phi l O)) (by
    obtain ⟨r, hr⟩ := phi_X_mod l O
    have h : letφ (phi l O) (letπ : LetA O n) = letπ ^ l + (l : LetA O n) * fun _ => r := funext fun _ => hr
    refine Fon.isUnit_of_l_dvd (l := l) ((isUnit_toEE_π l O n).pow l) ⟨toEE l O n fun _ => r, ?_⟩
    rw [h]; simp)
theorem phiEE_toEE (a : LetA O n) : phiEE l O n (toEE l O n a) = toEE l O n (letφ (phi l O) a) :=
  extEE_toEE _ _ _
def actEE1 (c : ℤ_[l]ˣ) : EE l O n →ₐ[O] EE l O n :=
  extEE (letγ (act l O c)) (by
    obtain ⟨v, hv, h⟩ := act_X_unit l O c
    have h' : letγ (act l O c) (letπ : LetA O n) = letπ * fun _ => v := funext fun _ => h
    rw [h', map_mul]
    exact (isUnit_toEE_π l O n).mul ((Pi.isUnit_iff.2 fun _ => hv).map _))
theorem actEE1_toEE (c : ℤ_[l]ˣ) (a : LetA O n) :
    actEE1 l O n c (toEE l O n a) = toEE l O n (letγ (act l O c) a) := extEE_toEE _ _ _
def actEE : ℤ_[l]ˣ →* (EE l O n →ₐ[O] EE l O n) where
  toFun := actEE1 l O n
  map_one' := AlgHom.coe_ringHom_injective (EE_hom_ext fun a => (actEE1_toEE l O n 1 a).trans
    (congrArg (toEE l O n) (funext fun i => act_one l O (a i))))
  map_mul' c c' := AlgHom.coe_ringHom_injective (EE_hom_ext fun a => by
    change actEE1 l O n (c * c') _ = actEE1 l O n c (actEE1 l O n c' _)
    rw [actEE1_toEE, actEE1_toEE, actEE1_toEE]
    exact congrArg (toEE l O n) (funext fun i => (act_act l O c c' (a i)).symm))
def toPiEE : EE l O n →+* Fon.EE l O n :=
  liftEE (algebraMap (LetA O n) (Fon.EE l O n)) (Fon.EE_isUnit_π l O n)
end Completion
end Rings₀
open Series Completion
def clW (S : Set (WCb l)) : Set (WCb l) :=
  {x | ∀ k : ℕ, ∃ y ∈ S, x - y ∈ Ideal.span {((l : ℕ) : WCb l) ^ k}}
variable {l}
theorem mem_clW {S : Set (WCb l)} {x : WCb l} :
    x ∈ clW l S ↔ ∀ k : ℕ, ∃ y ∈ S, (l : WCb l) ^ k ∣ x - y := by
  simp only [clW, Set.mem_setOf_eq, Ideal.mem_span_singleton]
def clAlg (S : Subalgebra ℤ_[l] (WCb l)) : Subalgebra ℤ_[l] (WCb l) where
  carrier := clW l S
  add_mem' {a b} ha hb := mem_clW.2 fun k => by
    obtain ⟨x, hx, h⟩ := mem_clW.1 ha k
    obtain ⟨y, hy, h'⟩ := mem_clW.1 hb k
    exact ⟨x + y, S.add_mem hx hy, by convert h.add h' using 1; ring⟩
  mul_mem' {a b} ha hb := mem_clW.2 fun k => by
    obtain ⟨x, hx, h⟩ := mem_clW.1 ha k
    obtain ⟨y, hy, h'⟩ := mem_clW.1 hb k
    exact ⟨x * y, S.mul_mem hx hy, by convert (h.mul_right b).add (h'.mul_left x) using 1; ring⟩
  algebraMap_mem' z := mem_clW.2 fun _ => ⟨_, S.algebraMap_mem z, by simp⟩
theorem mem_clAlg {S : Subalgebra ℤ_[l] (WCb l)} {x : WCb l} :
    x ∈ clAlg S ↔ ∀ k : ℕ, ∃ y ∈ S, (l : WCb l) ^ k ∣ x - y := mem_clW
theorem le_clAlg (S : Subalgebra ℤ_[l] (WCb l)) : S ≤ clAlg S :=
  fun x hx => mem_clAlg.2 fun _ => ⟨x, hx, by simp⟩
def IsIo (e : OCb l) (io : PowerSeries ℤ_[l] →ₐ[ℤ_[l]] Ainf l) : Prop :=
  io PowerSeries.X = WittVector.teichmuller l e - 1
theorem coeff_mem {A : Type} [CommRing A] [Algebra ℤ_[l] A] (S : Subalgebra ℤ_[l] A) {a : A}
    (ha : a ∈ S) (m k i : ℕ) :
    (Polynomial.X ^ m - Polynomial.C a * Polynomial.X ^ k : Polynomial A).coeff i ∈ S := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow]
  refine S.sub_mem ?_ ?_ <;> split_ifs <;> first | exact one_mem _ | exact zero_mem _ | exact ha
section Rings
variable (io : PowerSeries ℤ_[l] →ₐ[ℤ_[l]] Ainf l)
def E0loc : Subalgebra ℤ_[l] (WCb l) where
  carrier := {x | ∃ (a : PowerSeries ℤ_[l]) (m : ℕ), x * inclW l (io PowerSeries.X) ^ m = inclW l (io a)}
  add_mem' := by
    rintro x y ⟨a, m, h⟩ ⟨b, n, h'⟩
    refine ⟨a * PowerSeries.X ^ n + b * PowerSeries.X ^ m, m + n, ?_⟩
    simp only [map_add, map_mul, map_pow, ← h, ← h']
    ring
  mul_mem' := by
    rintro x y ⟨a, m, h⟩ ⟨b, n, h'⟩
    refine ⟨a * b, m + n, ?_⟩
    simp only [map_mul, ← h, ← h']
    ring
  algebraMap_mem' z := ⟨algebraMap _ _ z, 0, by
    rw [pow_zero, mul_one, io.commutes]; exact ((inclWA l).commutes z).symm⟩
def E0 : Subalgebra ℤ_[l] (WCb l) := clAlg (E0loc io)
def simpleRoots : Set (WCb l) :=
  {y | ∃ f : Polynomial (WCb l), f.Monic ∧ (∀ i, f.coeff i ∈ E0 io) ∧ f.eval y = 0 ∧
    IsUnit (f.derivative.eval y)}
def EurAlg : Subalgebra ℤ_[l] (WCb l) := Algebra.adjoin ℤ_[l] (simpleRoots io)
def Eur : Subalgebra ℤ_[l] (WCb l) := clAlg (EurAlg io)
theorem simpleRoots_subset_Eur : simpleRoots io ⊆ Eur io :=
  fun _ hy => le_clAlg _ (Algebra.subset_adjoin hy)
variable {io}
variable (io)
theorem teichmuller_mem_Eur {a : Cb l} {d : ℕ} (hd : 0 < d) (ha : a ^ l ^ d = a) :
    WittVector.teichmuller l a ∈ Eur io := by
  have h1 : 1 < l ^ d := Nat.one_lt_pow hd.ne' (Fact.out : l.Prime).one_lt
  refine simpleRoots_subset_Eur io ⟨Polynomial.X ^ l ^ d - Polynomial.X,
    Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X]; exact_mod_cast h1), fun i => ?_, ?_, ?_⟩
  · have h := coeff_mem (E0 io) (E0 io).one_mem (l ^ d) 1 i
    rwa [pow_one, map_one, one_mul] at h
  · rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← map_pow, ha, sub_self]
  · apply WittVector.isUnit_of_coeff_zero_ne_zero
    rw [← WittVector.constantCoeff_apply, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_X, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_one, map_sub, map_mul, map_natCast, map_one, Nat.cast_pow, CharP.cast_eq_zero,
      zero_pow hd.ne', zero_mul, zero_sub]
    exact neg_ne_zero.2 one_ne_zero
end Rings
section Module
@[reducible] def leftModuleGen (O R M : Type) [CommRing O] [CommRing R] [Algebra O R] [AddCommGroup M]
    [Module O M] : Module R (R ⊗[O] M) := inferInstance
@[reducible] def leftSMulGen (O R M : Type) [CommRing O] [CommRing R] [Algebra O R] [AddCommGroup M]
    [Module O M] : SMul R (R ⊗[O] M) := inferInstance
variable {G : Type} [Group G] [TopologicalSpace G]
scoped instance smulTW (LL : FinExt l) (T : LocLat G ℚ_[l] ↥LL.1 ↥(OL LL)) : SMul (RW LL) (TW (RW LL) T) :=
  leftSMulGen _ _ _
scoped instance moduleTW (LL : FinExt l) (T : LocLat G ℚ_[l] ↥LL.1 ↥(OL LL)) :
    Module (RW LL) (TW (RW LL) T) :=
  leftModuleGen _ _ _
def EurT (LL : FinExt l) (io : PowerSeries ℤ_[l] →ₐ[ℤ_[l]] Ainf l) (T : LocLat G ℚ_[l] ↥LL.1 ↥(OL LL)) :
    Submodule ↥(OL LL) (TW (RW LL) T) :=
  Submodule.span ↥(OL LL) {z | ∃ w ∈ Eur io, ∃ t : ↥T.L.T,
    z = ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] w) ⊗ₜ[↥(OL LL)] t}
variable {LL : FinExt l} {io : PowerSeries ℤ_[l] →ₐ[ℤ_[l]] Ainf l} {T : LocLat G ℚ_[l] ↥LL.1 ↥(OL LL)}
end Module
def FonD {P : LocPrime l} (AI : LocAinf l P) (K LL : FinExt l)
    (io : PowerSeries ℤ_[l] →ₐ[ℤ_[l]] Ainf l) (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) :
    Submodule ↥(OL LL) (TW (RW LL) T) :=
  EurT LL io T ⊓ ⨅ g : {g : ↥(GK K) // P.χQ (g : GQ l) = 1},
    LinearMap.eqLocus (TWact (AI.gRW LL (g.1 : GQ l)) T g.1)
      (LinearMap.id : TW (RW LL) T →ₗ[↥(OL LL)] TW (RW LL) T)
section Fon
variable {P : LocPrime l} {AI : LocAinf l P} {K LL : FinExt l}
  {io : PowerSeries ℤ_[l] →ₐ[ℤ_[l]] Ainf l} {T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)}
end Fon
example : phi 2 ℤ_[2] PowerSeries.X = PowerSeries.X ^ 2 + 2 * PowerSeries.X := by rw [phi_X]; ring
example : QQ 2 ℤ_[2] 2 = PowerSeries.X ^ 2 + 2 * PowerSeries.X + 2 := by
  simp [QQ, XX, Finset.sum_range_succ]; ring
example (io : PowerSeries ℤ_[l] →ₐ[ℤ_[l]] Ainf l) (a : Cb l) (ha : a ^ l ^ 2 = a) :
    (l : WCb l) * WittVector.teichmuller l a ∈ Eur io :=
  (Eur io).mul_mem (natCast_mem _ l) (teichmuller_mem_Eur io two_pos ha)
example (O : Type) [CommRing O] [Algebra ℤ_[l] O] (n : ℕ) :
    phiEE l O n (toEE l O n letπ) = (1 + toEE l O n letπ) ^ l - 1 := by
  have h : letφ (phi l O) (letπ : LetA O n) = (1 + letπ) ^ l - 1 := funext fun _ => phi_X l O
  rw [phiEE_toEE, h]; simp
end GlobalTheory.Cyc


