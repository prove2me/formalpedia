-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.exists_bCrisPlus_fixed
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:48:30.651624+00:00
-- url     : https://prove2.me/submissions/f5e27ec3-4233-4b0c-87ba-3b2af9fbcc6f

import Mathlib
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
import Definitions.hex_9a.hex_1d.Def_GroundTheory_PAdicHodge_BCrisGalois
import Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_9f.hex_e1.Def_GroundTheory_PAdicHodge_FactorizationFactorialLe
import Theorems.hex_2c.hex_62.Thm_GroundTheory_PAdicHodge_ACris_coe_thetaZero
import Theorems.hex_8c.hex_e8.Thm_GroundTheory_PAdicHodge_ACris_eq_of_pow_eq_one_of_theta_eq
import Theorems.hex_25.hex_e8.Thm_GroundTheory_PAdicHodge_ACris_exists_teichmuller_rootOfUnity
import Theorems.hex_0d.hex_91.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_algebraMap
import Theorems.hex_df.hex_63.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_gal_smul
import Theorems.hex_43.hex_16.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_injective
import Theorems.hex_d8.hex_8d.Thm_GroundTheory_PAdicHodge_ACris_iotaQ_of
import Theorems.hex_31.hex_64.Thm_GroundTheory_PAdicHodge_ACris_iota_of
import Theorems.hex_fe.hex_ea.Thm_GroundTheory_PAdicHodge_ACris_mem_algClInBCrisPlus
import Theorems.hex_5b.hex_da.Thm_GroundTheory_PAdicHodge_ACris_norm_eq_one_of_pow_eq_one
import Theorems.hex_da.hex_7b.Thm_GroundTheory_PAdicHodge_ACris_thetaField_toBDeRhamPlus
import Theorems.hex_47.hex_f4.Thm_GroundTheory_PAdicHodge_ACris_theta_algebraMap
import Theorems.hex_87.hex_8b.Thm_GroundTheory_PAdicHodge_ACris_theta_of
import Theorems.hex_2d.hex_fa.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_isPrincipal_ker_fontaineTheta
import Theorems.hex_73.hex_55.Thm_GroundTheory_PAdicHodge_gal_smul_algClToBdR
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
open _root_.WittVector Polynomial
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "φW" => WittVector.frobeniusEquiv p (PreTilt (normInteger ℂ_[p]) p)
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
variable [FiniteDimensional ℚ_[p] K]
omit [FiniteDimensional ℚ_[p] K]
theorem solution {k : PadicAlgCl p} (hk : k ∈ maxUnramified p K) :
    ∃ x : BCrisPlus ℂ_[p] p, (∀ σ : Gal(PadicAlgCl p/K), σ • x = x) ∧
      iotaPlus ℂ_[p] p x = algClToBdR p k := by
  obtain ⟨x, hx⟩ := (mem_algClInBCrisPlus (p := p)).1 (unramifiedClosure_le hk.2)
  refine ⟨x, fun σ => iotaPlus_injective (K := ℂ_[p]) (p := p) ?_, hx⟩
  rw [iotaPlus_gal_smul, hx, gal_smul_algClToBdR]
  congr 1
  exact σ.commutes ⟨k, hk.1⟩
