-- Prove2me | solution 1 for UpperTheory.RingBr.p_dvd_mu_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:46:45.43205+00:00
-- url     : https://prove2.me/submissions/9ee7e521-f4c6-4559-bc3b-f4267137e91e

import Mathlib
import Definitions.hex_66.hex_4a.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_CrisTheta
import Definitions.hex_fe.hex_08.Def_Development_AutomorphicArithmetic_TeichmullerLogarithm_CyclotomicPowSubOneNilpotent
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap


section
open Ideal Reformulated.AutPerF
universe u
namespace UpperTheory.RingBr
private theorem geom_sum_eq_pow_poly (p : ℕ) [Fact p.Prime] :
    (∑ i ∈ Finset.range p, (Polynomial.X : Polynomial (ZMod p)) ^ i)
      = (Polynomial.X - 1) ^ (p - 1) := by
  have hp : p.Prime := Fact.out
  have h0 : (Polynomial.X - 1 : Polynomial (ZMod p)) ≠ 0 := by
    simpa using Polynomial.X_sub_C_ne_zero (1 : ZMod p)
  apply mul_right_cancel₀ h0
  rw [geom_sum_mul, ← pow_succ, Nat.sub_add_cancel hp.one_le, sub_pow_char, one_pow]
private theorem cyclotomic_pow_sub_one_nilpotent {B : Type*} [CommRing B] (p : ℕ) [Fact p.Prime] (hB : (p : B) = 0)
    (z : B) (h : (z - 1) ^ p = 0 ∨ (∑ i ∈ Finset.range p, z ^ i) ^ p = 0) :
    (z ^ p - 1) ^ (p - 1) = 0 := by
  have hp : p.Prime := Fact.out
  rcases subsingleton_or_nontrivial B with hs | hn
  · exact Subsingleton.elim _ _
  haveI : CharP B p := (CharP.charP_iff_prime_eq_zero hp).2 hB
  have h1 : z ^ p - 1 = (z - 1) ^ p := by rw [sub_pow_char, one_pow]
  rw [h1]
  rcases h with h | h
  · rw [h, zero_pow]
    have := hp.two_le
    omega
  · letI : Algebra (ZMod p) B := ZMod.algebra B p
    have h2 := congrArg (Polynomial.aeval z) (geom_sum_eq_pow_poly p)
    simp only [map_sum, map_pow, map_sub, map_one, Polynomial.aeval_X] at h2
    rw [h2] at h
    rw [← pow_mul, mul_comm, pow_mul, h]
private theorem dvd_prod_shift_sub_prod {A : Type*} [CommRing A] (p : ℕ) [Fact p.Prime] (z : A)
    (h : (p : A) ∣ (z - 1) ^ p ∨ (p : A) ∣ (∑ i ∈ Finset.range p, z ^ i) ^ p) :
    (p : A) ∣ (z ^ p - 1) ^ (p - 1) := by
  simp only [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_pow, map_sub,
    map_one, map_sum] at h ⊢
  refine cyclotomic_pow_sub_one_nilpotent p ?_ _ h
  rw [← map_natCast (Ideal.Quotient.mk (span {(p : A)})), Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _
variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
private theorem p_dvd_pow_of_theta (x : Ainf p R) (hx : Ainf.theta p R x = 0) :
    (p : Acris p R) ∣ (algebraMap (Ainf p R) (Acris p R) x) ^ p := by
  have h := AcrisZero.factorial_dvd_pow_of_mem_pdIdeal (AcrisZero.algebraMap_mem_pdIdeal x hx) p
  have h2 := map_dvd (algebraMap (AcrisZero p R) (Acris p R)) h
  rw [map_natCast, map_pow, ← IsScalarTower.algebraMap_apply] at h2
  exact (Nat.cast_dvd_cast (Nat.dvd_factorial (Fact.out : p.Prime).pos le_rfl)).trans h2
end UpperTheory.RingBr
end

set_option autoImplicit false
open Ideal Reformulated.AutPerF
universe u
open UpperTheory UpperTheory.RingBr
variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
namespace UpperTheory.RingBr
theorem _root_.solution [IsDomain R] (η : tateModule p R) :
    (p : Acris p R) ∣ (algebraMap (Ainf p R) (Acris p R) (Ainf.teich p η.1 - 1)) ^ (p - 1) := by
  obtain ⟨y, hy⟩ : ∃ y : Tilt p R, y ^ p = η.1 :=
    ⟨(frobeniusEquiv (Tilt p R) p).symm η.1, frobeniusEquiv_symm_pow_p _ _ _⟩
  have hη : PreTilt.untilt η.1 = 1 := η.2
  have hθ : Ainf.theta p R (Ainf.teich p y) ^ p = 1 := by
    rw [← map_pow, ← map_pow, hy, Ainf.theta_teich, hη]
  rw [← hy, map_pow, map_sub, map_pow, map_one]
  apply dvd_prod_shift_sub_prod
  have hm := geom_sum_mul (Ainf.theta p R (Ainf.teich p y)) p
  rw [hθ, sub_self] at hm
  rcases mul_eq_zero.1 hm with h | h
  · right
    have := p_dvd_pow_of_theta (∑ i ∈ Finset.range p, Ainf.teich p y ^ i)
      (by simpa only [map_sum, map_pow] using h)
    simpa only [map_sum, map_pow] using this
  · left
    have := p_dvd_pow_of_theta (Ainf.teich p y - 1) (by simpa only [map_sub, map_one] using h)
    simpa only [map_sub, map_one] using this
end UpperTheory.RingBr
