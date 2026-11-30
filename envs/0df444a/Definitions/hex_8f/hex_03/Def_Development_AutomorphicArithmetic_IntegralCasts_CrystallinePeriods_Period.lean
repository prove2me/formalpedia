-- Prove2me | Definitions.hex_8f.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Period
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Period
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:41:28.495699+00:00
-- url     : https://prove2.me/theorems/8f0316fa-b1c0-4d51-9d3f-27827ac238d9
-- title:
--   Period
-- statement:
--   Definitions and structural lemmas for Period, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Period.lean

import Mathlib
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Theorems.hex_e3.hex_5d.Thm_Reformulated_AutPerF_Acris_eq_zero_of_forall_dvd
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_94.hex_3f.Thm_Reformulated_AutPerF_Acris_logTeich_pow
import Theorems.hex_08.hex_af.Thm_Reformulated_AutPerF_Bcris_logTeich_mul
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_ae.hex_8f.Thm_Reformulated_AutPerF_Bcris_logTeich_pow
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext
import Theorems.hex_88.hex_02.Thm_Reformulated_AutPerF_Bst_logFlat_twist
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_e2.hex_04.Thm_Reformulated_AutPerF_IsPrimitive_exists_unit
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_4f.hex_01.Thm_Reformulated_AutPerF_PFlat_twist_div_eq
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_63.hex_4e.Thm_Reformulated_AutPerF_isPrimitive_eps
import Theorems.hex_56.hex_38.Thm_Reformulated_AutPerF_tateModule_exists_padicPow_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap


set_option autoImplicit false
noncomputable section
open Ideal
namespace Reformulated.AutPerF
universe u v
section Poly
variable {A : Type u} [CommRing A]
end Poly
variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
open tateModule
theorem Acris.logTeich_padicPow (η : tateModule p R) (a : ℤ_[p]) :
    Acris.logTeich (padicPow η a) = algebraMap ℤ_[p] (Acris p R) a * Acris.logTeich η := by
  rw [← sub_eq_zero]
  refine Acris.eq_zero_of_forall_dvd fun k => ?_
  have h := Ideal.mem_span_singleton.1 (PadicInt.appr_spec k a)
  obtain ⟨η', hη'⟩ := exists_padicPow_eq η h
  obtain ⟨b, hb⟩ := h
  refine ⟨Acris.logTeich η' - algebraMap ℤ_[p] (Acris p R) b * Acris.logTeich η, ?_⟩
  have ha : algebraMap ℤ_[p] (Acris p R) a =
      (a.appr k : Acris p R) + (p : Acris p R) ^ k * algebraMap ℤ_[p] (Acris p R) b := by
    conv_lhs => rw [← sub_add_cancel a (a.appr k), hb]
    rw [map_add, map_mul, map_pow, map_natCast, map_natCast, add_comm]
  rw [hη', Acris.logTeich_mul, Acris.logTeich_pow, Acris.logTeich_pow, ha, Nat.cast_pow]
  ring
theorem Acris.logTeich_padicPow_eq_smul (η : tateModule p R) (a : ℤ_[p]) :
    Acris.logTeich (padicPow η a) = a • Acris.logTeich η := by
  rw [Acris.logTeich_padicPow, Algebra.smul_def]
variable (p R) in

def Acris.logTeichLinear : Additive (tateModule p R) →ₗ[ℤ_[p]] Acris p R where
  toFun η := Acris.logTeich η.toMul
  map_add' _ _ := Acris.logTeich_mul _ _
  map_smul' a η := Acris.logTeich_padicPow_eq_smul η.toMul a
theorem Bcris.algebraMap_padicInt (a : ℤ_[p]) :
    algebraMap ℚ_[p] (Bcris p R) a =
      algebraMap (Acris p R) _ (algebraMap ℤ_[p] (Acris p R) a) :=
  congrArg (algebraMap (BcrisPlus p R) (Bcris p R)) (BcrisPlus.algebraMap_padicInt a)
theorem Bcris.logTeich_padicPow (η : tateModule p R) (a : ℤ_[p]) :
    Bcris.logTeich (padicPow η a) = algebraMap ℚ_[p] (Bcris p R) a * Bcris.logTeich η := by
  rw [Bcris.logTeich, Acris.logTeich_padicPow, map_mul, Bcris.algebraMap_padicInt]
  rfl
theorem IsPrimitive.isLocalization_away [IsDomain R] {ε : tateModule p R} (hε : IsPrimitive ε) :
    IsLocalization.Away (algebraMap (Acris p R) (BcrisPlus p R) (Acris.logTeich ε))
      (Bcris p R) := by
  refine (IsLocalization.iff_of_le_of_exists_dvd (S := Bcris p R) _ (BcrisPlus.periods p R)
    ?_ ?_).2 inferInstance
  · exact Submonoid.powers_le.2 (Submonoid.subset_closure ⟨ε, hε, rfl⟩)
  · intro x hx
    induction hx using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨ε', hε', rfl⟩ := hx
      obtain ⟨a, ha⟩ := hε'.exists_unit hε
      refine ⟨_, Submonoid.mem_powers _, ?_⟩
      rw [ha, Acris.logTeich_padicPow, map_mul]
      exact dvd_mul_left _ _
    | one => exact ⟨1, one_mem _, dvd_rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha, hxa⟩ := hx
      obtain ⟨b, hb, hyb⟩ := hy
      exact ⟨a * b, mul_mem ha hb, mul_dvd_mul hxa hyb⟩
section Good
variable [IsDomain R] [ValuationRing R] [IsAlgClosed (FractionRing R)] [CharZero R]
variable (p R)
def Acris.t : Acris p R := Acris.logTeich (eps p R)
def BcrisPlus.t : BcrisPlus p R := algebraMap (Acris p R) _ (Acris.t p R)
def Bcris.t : Bcris p R := algebraMap (Acris p R) _ (Acris.t p R)
instance Bcris.isLocalization_away_alt : IsLocalization.Away (BcrisPlus.t p R) (Bcris p R) :=
  (isPrimitive_eps p R).isLocalization_away
variable {p R}
def PFlat.cocycle (ϖ : PFlat p R) (e : R ≃+* R) : ℤ_[p] :=
  ((isPrimitive_eps p R).padicPowEquiv.symm ((PFlat.map p (e : R →+* R) ϖ).div ϖ)).toAdd
end Good
namespace Bst
open Polynomial
variable [IsDomain R] [CharZero R] [ValuationRing R]
def toPolynomial (ϖ : PFlat p R) : Bst p R →ₐ[Bcris p R] (Bcris p R)[X] :=
  { lift (C : Bcris p R →+* (Bcris p R)[X]) (fun ϖ' => C (Bcris.logTeich (ϖ'.div ϖ)) + X)
      (fun η ϖ' => by rw [PFlat.twist_div_eq, Bcris.logTeich_mul, map_add, add_assoc]) with
    commutes' := fun x => lift_algebraMap _ _ _ x }
theorem toPolynomial_logFlat (ϖ ϖ' : PFlat p R) :
    toPolynomial ϖ (logFlat ϖ') = C (Bcris.logTeich (ϖ'.div ϖ)) + X :=
  lift_logFlat (C : Bcris p R →+* (Bcris p R)[X]) (fun ϖ' => C (Bcris.logTeich (ϖ'.div ϖ)) + X)
    (fun η ϖ' => by rw [PFlat.twist_div_eq, Bcris.logTeich_mul, map_add, add_assoc]) ϖ'
def polynomialEquiv (ϖ : PFlat p R) : (Bcris p R)[X] ≃ₐ[Bcris p R] Bst p R :=
  AlgEquiv.ofAlgHom (aeval (logFlat ϖ)) (toPolynomial ϖ)
    (AlgHom.coe_ringHom_injective (hom_ext (fun x => by simp) (fun ϖ' => by
      change aeval (logFlat ϖ) (toPolynomial ϖ (logFlat ϖ')) = logFlat ϖ'
      rw [toPolynomial_logFlat, map_add, aeval_C, aeval_X, ← logFlat_twist, PFlat.twist_div])))
    (Polynomial.algHom_ext (by simp [toPolynomial_logFlat]))
variable [IsAlgClosed (FractionRing R)]
variable (p R) in

def u : Bst p R := logFlat (pflat p R)
end Bst
end Reformulated.AutPerF


