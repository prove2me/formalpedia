-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.mem_unramifiedClosure_of_mem_fracBCris
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:47:16.008849+00:00
-- url     : https://prove2.me/submissions/36f31d64-5419-4d6b-9013-4d33ffd808b7

import Mathlib
import Definitions.hex_55.hex_8c.Def_GroundTheory_PAdicHodge_BCrisNewtonFrac
import Definitions.hex_a8.hex_16.Def_GroundTheory_PAdicHodge_BCrisRegular
import Definitions.hex_e5.hex_87.Def_GroundTheory_PAdicHodge_BCrisNewton
import Definitions.hex_9f.hex_e1.Def_GroundTheory_PAdicHodge_FactorizationFactorialLe
import Theorems.hex_cf.hex_3a.Thm_GroundTheory_PAdicHodge_ACris_IsACrisFraction_mul
import Theorems.hex_88.hex_03.Thm_GroundTheory_PAdicHodge_ACris_IsACrisFraction_norm_le
import Theorems.hex_aa.hex_ea.Thm_GroundTheory_PAdicHodge_ACris_IsACrisFraction_pow
import Theorems.hex_c1.hex_05.Thm_GroundTheory_PAdicHodge_ACris_IsACrisFraction_sub
import Theorems.hex_2c.hex_62.Thm_GroundTheory_PAdicHodge_ACris_coe_thetaZero
import Theorems.hex_8c.hex_e8.Thm_GroundTheory_PAdicHodge_ACris_eq_of_pow_eq_one_of_theta_eq
import Theorems.hex_99.hex_4a.Thm_GroundTheory_PAdicHodge_ACris_exists_mul_pow_eq_of_away
import Theorems.hex_25.hex_e8.Thm_GroundTheory_PAdicHodge_ACris_exists_teichmuller_rootOfUnity
import Theorems.hex_0d.hex_91.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_algebraMap
import Theorems.hex_d8.hex_8d.Thm_GroundTheory_PAdicHodge_ACris_iotaQ_of
import Theorems.hex_31.hex_64.Thm_GroundTheory_PAdicHodge_ACris_iota_of
import Theorems.hex_00.hex_17.Thm_GroundTheory_PAdicHodge_ACris_isACrisFraction_of_mem_fracBCris
import Theorems.hex_fe.hex_ea.Thm_GroundTheory_PAdicHodge_ACris_mem_algClInBCrisPlus
import Theorems.hex_5b.hex_da.Thm_GroundTheory_PAdicHodge_ACris_norm_eq_one_of_pow_eq_one
import Theorems.hex_5f.hex_76.Thm_GroundTheory_PAdicHodge_ACris_norm_p_algCl_lt_one
import Theorems.hex_06.hex_e7.Thm_GroundTheory_PAdicHodge_ACris_norm_sub_pow_sub_le
import Theorems.hex_da.hex_7b.Thm_GroundTheory_PAdicHodge_ACris_thetaField_toBDeRhamPlus
import Theorems.hex_47.hex_f4.Thm_GroundTheory_PAdicHodge_ACris_theta_algebraMap
import Theorems.hex_87.hex_8b.Thm_GroundTheory_PAdicHodge_ACris_theta_of
import Theorems.hex_2d.hex_fa.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_isPrincipal_ker_fontaineTheta
import Theorems.hex_1a.hex_18.Thm_GroundTheory_PAdicHodge_exists_approx_of_pow_sub
import Theorems.hex_a4.hex_8c.Thm_GroundTheory_PAdicHodge_exists_lt_norm_pow_sub_lt
import Theorems.hex_50.hex_7b.Thm_GroundTheory_PAdicHodge_mem_unramifiedClosure_of_forall_approx
import Theorems.hex_fd.hex_ca.Thm_GroundTheory_PAdicHodge_thetaAlgHom_algClToBdR
import Theorems.hex_19.hex_66.Thm_GroundTheory_PAdicHodge_thetaAlgHom_apply
import Theorems.hex_4d.hex_cd.Thm_P2M_GroundTheory_PAdicHodge_ACris_eval__iota_3d791609d947
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxSynthPendingDepth 1

section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
open Ideal WittVector IsLocalRing
namespace IsPerfectoidField
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable (p : ℕ) [Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝕎𝒪♭" => WittVector p (PreTilt (normInteger K) p)
local notation "𝔹" => BDeRhamPlus (normInteger K) p
variable {p}
variable (K p)
end IsPerfectoidField
end GroundTheory.PAdicHodge
end
end
section
noncomputable section
namespace GroundTheory.PAdicHodge
open _root_.WittVector
namespace ACris
section Quot
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p] [CharZero K]
local notation "𝔸" => Localization.Away (p : AInf K p)
end Quot
end ACris
end GroundTheory.PAdicHodge
end
end
section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
open Ideal WittVector IsLocalRing
section General
variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (span {(p : R)}) R]
local notation "𝕎R♭" => WittVector p (PreTilt R p)
local notation "𝔸" => Localization.Away (p : WittVector p (PreTilt R p))
end General
end GroundTheory.PAdicHodge
end
end
section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
open Ideal WittVector IsLocalRing
section General
variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (span {(p : R)}) R]
local notation "𝕎R♭" => WittVector p (PreTilt R p)
local notation "𝔸" => Localization.Away (p : WittVector p (PreTilt R p))
variable {R p}
end General
end GroundTheory.PAdicHodge
end
end
section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
open Ideal WittVector IsLocalRing
section General
variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (span {(p : R)}) R]
local notation "𝕎R♭" => WittVector p (PreTilt R p)
local notation "𝔸" => Localization.Away (p : WittVector p (PreTilt R p))
variable {R p}
end General
end GroundTheory.PAdicHodge
end
end
section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
open Ideal WittVector IsLocalRing
section Abstract
variable {B : Type*} [CommRing B]
end Abstract
end GroundTheory.PAdicHodge
end
end
section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
open _root_.WittVector
namespace ACris
section General
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger K) p)
variable [CharZero K]
theorem exists_thetaField_iota_eq (y : ACris K p) :
    ∃ a : ACrisZero K p,
      IsPerfectoidField.thetaBDeRhamPlusField p (iota K p y) = thetaAway K p (a : 𝔸) := by
  obtain ⟨a, ha, hae⟩ := Subring.mem_map.1 (embedding₂ K p 1 y).2
  refine ⟨⟨a, ha⟩, ?_⟩
  let B := _root_.AdicCompletion (kerAway K p) 𝔸
  let G : B →+* K := IsPerfectoidField.thetaBDeRhamPlusField (K := K) p
  let ι' : ACris K p →+* B := iota K p
  have hι : ∀ y, _root_.AdicCompletion.evalₐ (kerAway K p) 1 (ι' y) = iotaQ K p 1 y :=
    fun y => evalₐ_iota 1 y
  let b : B := ι' y - ι' (_root_.AdicCompletion.of _ _ ⟨a, ha⟩)
  have h1 : _root_.AdicCompletion.evalₐ (kerAway K p) 1 b = 0 := by
    change _root_.AdicCompletion.evalₐ (kerAway K p) 1
      (ι' y - ι' (_root_.AdicCompletion.of _ _ ⟨a, ha⟩)) = 0
    rw [map_sub, hι, hι, iotaQ_of, sub_eq_zero]
    exact hae.symm
  have h2 : b ∈ (kerAway K p ^ 1).map (algebraMap 𝔸 B) := by
    rw [← ker_adicCompletion_evalₐ (fg_ker_fontaineThetaInvertP ker_eq_span_xiGen) 1,
      RingHom.mem_ker]
    exact h1
  have hle : (kerAway K p ^ 1).map (algebraMap 𝔸 B) ≤ RingHom.ker G := by
    rw [pow_one, Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change thetaAway K p x = 0
    rw [thetaAway, RingHom.comp_apply, RingHom.mem_ker.1 hx, map_zero]
  have h0 : G b = 0 := RingHom.mem_ker.1 (hle h2)
  have h3 : G b = IsPerfectoidField.thetaBDeRhamPlusField p (iota K p y) -
      thetaAway K p a := by
    change IsPerfectoidField.thetaBDeRhamPlusField p
      (iota K p y - iota K p (_root_.AdicCompletion.of _ _ ⟨a, ha⟩)) = _
    rw [map_sub, iota_of, thetaField_toBDeRhamPlus]
  rw [h3, sub_eq_zero] at h0
  exact h0
end General
end ACris
end GroundTheory.PAdicHodge
end
end
section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
section ExtGeneric
variable {A B : Type*} [CommRing A] [CommRing B]
end ExtGeneric
end GroundTheory.PAdicHodge
end
end
section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
section ExtGeneric
variable {A B : Type*} [CommRing A] [CommRing B]
end ExtGeneric
end GroundTheory.PAdicHodge
end
end
section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
namespace ACris
section Ext
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
end Ext
end ACris
end GroundTheory.PAdicHodge
end
end
section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
open _root_.WittVector
namespace ACris
section General
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger K) p)
variable [CharZero K]
theorem thetaField_iota (y : ACris K p) :
    IsPerfectoidField.thetaBDeRhamPlusField p (iota K p y) = (theta K p y : K) := by
  let F : ACris K p →+* normInteger K :=
    ((IsPerfectoidField.thetaBDeRhamPlusField p).comp (iota K p)).codRestrict (normInteger K)
      fun y => by
        obtain ⟨a, ha⟩ := exists_thetaField_iota_eq (K := K) (p := p) y
        rw [RingHom.comp_apply, ha]
        exact acrisZero_le_thetaIntegral a.2
  have hF : F = theta K p := ringHom_ext fun a => Subtype.ext (by
    change IsPerfectoidField.thetaBDeRhamPlusField p (iota K p (_root_.AdicCompletion.of _ _ a)) = _
    rw [iota_of, thetaField_toBDeRhamPlus, theta_of, coe_thetaZero])
  exact congrArg Subtype.val (RingHom.congr_fun hF y)
end General
end ACris
end GroundTheory.PAdicHodge
end
end
section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
open _root_.WittVector Polynomial
namespace ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "φW" => WittVector.frobeniusEquiv p (PreTilt (normInteger ℂ_[p]) p)
section Teichmuller
theorem iota_teichmuller_rootOfUnity {ζ : PadicAlgCl p} {m : ℕ} (hm : 0 < m) (hc : m.Coprime p)
    (hζ : ζ ^ m = 1) :
    ∃ x : ACris ℂ_[p] p, iota ℂ_[p] p x = algClToBdR p ζ := by
  obtain ⟨T, hT, hθT⟩ := exists_teichmuller_rootOfUnity hm hc hζ
  refine ⟨algebraMap (AInf ℂ_[p] p) (ACris ℂ_[p] p) T, ?_⟩
  have hζ0 : (ζ : ℂ_[p]) ≠ 0 := by
    intro h
    have := norm_eq_one_of_pow_eq_one hm (show (ζ : ℂ_[p]) ^ m = 1 by
      rw [PadicComplex.coe_eq, ← map_pow, hζ, map_one])
    rw [h, norm_zero] at this
    exact zero_ne_one this
  apply eq_of_pow_eq_one_of_theta_eq hm
  · rw [← map_pow, ← map_pow, hT, map_one, map_one]
  · rw [← map_pow, hζ, map_one]
  · rw [thetaAlgHom_apply, thetaField_iota, theta_algebraMap, hθT, thetaAlgHom_algClToBdR]
  · rw [thetaAlgHom_algClToBdR]; exact hζ0
end Teichmuller
end ACris
end GroundTheory.PAdicHodge
end
end
section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
open _root_.WittVector Polynomial
namespace ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "φW" => WittVector.frobeniusEquiv p (PreTilt (normInteger ℂ_[p]) p)
section Unramified
theorem unramifiedClosure_le :
    (unramifiedClosure p).toSubalgebra ≤ algClInBCrisPlus (p := p) := by
  rw [unramifiedClosure, IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
    fun x _ => Algebra.IsAlgebraic.isAlgebraic x]
  refine Algebra.adjoin_le fun ζ hζ => ?_
  obtain ⟨m, hm, hc, hζm⟩ := hζ
  obtain ⟨x, hx⟩ := iota_teichmuller_rootOfUnity hm hc hζm
  exact ⟨algebraMap (ACris ℂ_[p] p) (BCrisPlus ℂ_[p] p) x, by
    show iotaPlus ℂ_[p] p _ = _
    rw [iotaPlus_algebraMap, hx]
    rfl⟩
end Unramified
end ACris
end GroundTheory.PAdicHodge
end
end
section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
namespace ACris
open _root_.WittVector Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
theorem isACrisFraction_of_mem {u : PadicAlgCl p} (hu : u ∈ unramifiedClosure p) :
    IsACrisFraction u := by
  obtain ⟨x, hx⟩ := mem_algClInBCrisPlus.1 (unramifiedClosure_le hu)
  obtain ⟨w, n, hw⟩ := exists_mul_pow_eq_of_away (iota ℂ_[p] p) (iotaPlus ℂ_[p] p)
    (fun a => iotaPlus_algebraMap a) x
  refine ⟨w, (p : ACris ℂ_[p] p) ^ n, fun h0 => ?_, ?_⟩
  · have := congrArg (iota ℂ_[p] p) h0
    rw [map_pow, map_natCast, map_zero, ← map_natCast (algebraMap ℚ_[p] 𝔹) p, ← map_pow] at this
    exact pow_ne_zero n (Nat.cast_ne_zero.2 hp.out.ne_zero : (p : ℚ_[p]) ≠ 0)
      ((algebraMap ℚ_[p] 𝔹).injective (by rw [this, map_zero]))
  · rw [← hw, hx, map_pow]
end ACris
end GroundTheory.PAdicHodge
end
end
section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
namespace ACris
open _root_.WittVector Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
theorem exists_approx_of_isACrisFraction (m : ℕ) :
    ∀ y : PadicAlgCl p, IsACrisFraction y → ‖y‖ ≤ 1 →
      ∃ u ∈ unramifiedClosure p, ‖y - u‖ ≤ ‖(p : PadicAlgCl p)‖ ^ m := by
  induction m with
  | zero => intro y _ hy1; exact ⟨0, zero_mem _, by rw [sub_zero, pow_zero]; exact hy1⟩
  | succ m ih =>
    intro y hy hy1
    have hp1 := norm_p_algCl_lt_one (p := p)
    obtain ⟨k₀, k₁, hk, hkk⟩ := exists_lt_norm_pow_sub_lt hy1 one_pos (fun k => p ^ k)
    set r := k₁ - k₀ with hr
    have hr1 : 1 ≤ r := by omega
    set z := y ^ p ^ r - y with hz
    have hyr : ‖y ^ p ^ r‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy1
    have hbin := norm_sub_pow_sub_le hp1 hyr hy1 k₀
    have hk1 : (y ^ p ^ r) ^ p ^ k₀ = y ^ p ^ k₁ := by
      rw [← pow_mul, ← pow_add, hr, Nat.sub_add_cancel hk.le]
    rw [hk1] at hbin
    have hz1 : ‖z ^ p ^ k₀‖ < 1 := by
      have e : z ^ p ^ k₀ = (z ^ p ^ k₀ - (y ^ p ^ k₁ - y ^ p ^ k₀)) + (y ^ p ^ k₁ - y ^ p ^ k₀) := by ring
      rw [e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hbin.trans_lt hp1) hkk)
    have hz2 : ‖z‖ < 1 := by
      rw [norm_pow] at hz1
      exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ hp.out.ne_zero)).1 hz1
    have hzf : IsACrisFraction z := (hy.pow _).sub hy
    have hz3 := hzf.norm_le hz2

    have hyC : ‖(y : ℂ_[p])‖ ≤ 1 := by rw [PadicComplex.norm_extends]; exact hy1
    have hzC : ‖(y : ℂ_[p]) ^ p ^ r - (y : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ ^ 1 := by
      rw [pow_one, ← PadicComplex.coe_natCast, PadicComplex.norm_extends]
      have : (y : ℂ_[p]) ^ p ^ r - (y : ℂ_[p]) = ((y ^ p ^ r - y : PadicAlgCl p) : ℂ_[p]) := by
        simp only [PadicComplex.coe_eq, map_sub, map_pow]
      rw [this, PadicComplex.norm_extends]
      exact hz3
    obtain ⟨u₀, hu₀, hu₀y⟩ := exists_approx_of_pow_sub hyC hr1 hzC
    rw [pow_one, ← PadicComplex.coe_natCast, PadicComplex.norm_extends,
      show (y : ℂ_[p]) - (u₀ : ℂ_[p]) = ((y - u₀ : PadicAlgCl p) : ℂ_[p]) by
        simp only [PadicComplex.coe_eq, map_sub],
      PadicComplex.norm_extends] at hu₀y

    have hpne : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
    set y' := (y - u₀) * (p : PadicAlgCl p)⁻¹ with hy'
    have hpinv : (p : PadicAlgCl p)⁻¹ ∈ unramifiedClosure p := inv_mem (natCast_mem _ p)
    have hy'f : IsACrisFraction y' := (hy.sub (isACrisFraction_of_mem hu₀)).mul
      (isACrisFraction_of_mem hpinv)
    have hnp0 : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.2 hpne
    have hy'1 : ‖y'‖ ≤ 1 := by
      rw [hy', norm_mul, norm_inv]
      rw [← div_eq_mul_inv]
      exact (div_le_one hnp0).2 hu₀y
    obtain ⟨u', hu', hu'y⟩ := ih y' hy'f hy'1
    refine ⟨u₀ + (p : PadicAlgCl p) * u', add_mem hu₀ (mul_mem (natCast_mem _ p) hu'), ?_⟩
    have e : y - (u₀ + (p : PadicAlgCl p) * u') = (p : PadicAlgCl p) * (y' - u') := by
      rw [hy']; field_simp; ring
    rw [e, norm_mul, pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_right hu'y (norm_nonneg _)
end ACris
end GroundTheory.PAdicHodge
end
end
section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
namespace ACris
open _root_.WittVector Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
theorem IsACrisFraction.mem_unramifiedClosure {y : PadicAlgCl p} (hy : IsACrisFraction y) :
    y ∈ unramifiedClosure p := by
  have hpne : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hp1 := norm_p_algCl_lt_one (p := p)
  have hnp0 : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.2 hpne
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (zero_lt_one.trans_le (le_max_left 1 ‖y‖)))
    hp1
  set y' := (p : PadicAlgCl p) ^ n * y
  have hy'1 : ‖y'‖ ≤ 1 := by
    rw [norm_mul, norm_pow]
    calc ‖(p : PadicAlgCl p)‖ ^ n * ‖y‖ ≤ (max 1 ‖y‖)⁻¹ * max 1 ‖y‖ :=
          mul_le_mul hn.le (le_max_right _ _) (norm_nonneg _) (by positivity)
      _ = 1 := inv_mul_cancel₀ (zero_lt_one.trans_le (le_max_left 1 ‖y‖)).ne'
  have hy'f : IsACrisFraction y' := (isACrisFraction_of_mem (pow_mem (natCast_mem _ p) n)).mul hy
  have hy' : y' ∈ unramifiedClosure p := mem_unramifiedClosure_of_forall_approx fun m =>
    exists_approx_of_isACrisFraction m y' hy'f hy'1
  have : y = ((p : PadicAlgCl p) ^ n)⁻¹ * y' := by
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hpne), one_mul]
  rw [this]
  exact mul_mem (inv_mem (pow_mem (natCast_mem _ p) n)) hy'
end ACris
end GroundTheory.PAdicHodge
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
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
open _root_.WittVector Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
theorem solution {y : PadicAlgCl p}
    (hy : algClToBdRField p y ∈ fracBCris hε hζ) : y ∈ unramifiedClosure p := by
  exact (isACrisFraction_of_mem_fracBCris hε hζ hy).mem_unramifiedClosure
