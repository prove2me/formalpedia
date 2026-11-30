-- Prove2me | Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
-- name    : GroundTheory_GlobalFields_TateThesis_AdelicChar
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T06:43:14.835054+00:00
-- url     : https://prove2.me/theorems/7a53a61d-7e8c-4780-be72-762b10f83e44
-- title:
--   Adelic Char
-- statement:
--   Definitions and structural lemmas for Adelic Char, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicChar.lean

import Theorems.hex_fd.hex_39.Thm_P2M_UpperTheory_Reformulated_B_Qh34_infiniteTrace_algebraMap__e3e49869e150
import Mathlib
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_45.hex_8e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InfiniteTraceAlgebraMap
import Theorems.hex_eb.hex_89.Thm_GroundTheory_Global_coe_mem_adicCompletionIntegers_iff
import Theorems.hex_da.hex_35.Thm_GroundTheory_Global_exists_sub_mem_integralFiniteAdeles

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum Topology Filter
open scoped NumberField.AdeleRing RestrictedProduct FourierTransform nonZeroDivisors
noncomputable section
theorem fourierChar_eq_one_iff (t : ℝ) : 𝐞 t = 1 ↔ ∃ n : ℤ, t = n := by
  rw [Real.fourierChar_apply', Circle.exp_eq_one]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) ?_⟩
    rw [hn]
    ring
  · rintro ⟨n, rfl⟩
    exact ⟨n, by ring⟩
theorem fourierChar_intCast (n : ℤ) : 𝐞 (n : ℝ) = 1 :=
  (fourierChar_eq_one_iff _).mpr ⟨n, rfl⟩
variable (K : Type*) [Field K] [NumberField K]
def infiniteTrace : InfiniteAdeleRing K →+ ℝ where
  toFun x := ∑ w : InfinitePlace K, (w.mult : ℝ) * (extensionEmbedding w (x w)).re
  map_zero' := by
    refine Finset.sum_eq_zero fun w _ => ?_
    show (w.mult : ℝ) * (extensionEmbedding w 0).re = 0
    simp
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    show (w.mult : ℝ) * (extensionEmbedding w (x w + y w)).re = _
    rw [map_add, Complex.add_re, mul_add]
theorem infiniteTrace_algebraMap (k : K) :
    infiniteTrace K (algebraMap K (InfiniteAdeleRing K) k) = (Algebra.trace ℚ K k : ℝ) :=
  by apply _root_.P2M_UpperTheory_Reformulated_B_Qh34_infiniteTrace_algebraMap__e3e49869e150 <;> assumption
theorem forall_mul_mem_iff_forall_trace_mem (k : K) :
    (∀ y ∈ differentIdeal ℤ (𝓞 K), k * algebraMap (𝓞 K) K y ∈ (algebraMap (𝓞 K) K).range) ↔
      ∀ a : 𝓞 K, Algebra.trace ℚ K (k * algebraMap (𝓞 K) K a) ∈ (algebraMap ℤ ℚ).range := by
  have hd := coeIdeal_differentIdeal (A := ℤ) (K := ℚ) (L := K) (B := 𝓞 K)
  have hdual0 : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
  have hD0 : ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
    rw [hd]
    exact inv_ne_zero hdual0
  have key : k ∈ ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)⁻¹ ↔
      k ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [hd, inv_inv]
  rw [FractionalIdeal.mem_inv_iff hD0,
    FractionalIdeal.mem_dual (one_ne_zero : (1 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0)] at key
  constructor
  · intro h a
    have := key.mp (fun y hy => ?_) (algebraMap (𝓞 K) K a) ?_
    · simpa [Algebra.traceForm_apply] using this
    · obtain ⟨y', hy', rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy
      obtain ⟨z, hz⟩ := h y' hy'
      exact (FractionalIdeal.mem_one_iff _).mpr ⟨z, hz⟩
    · exact (FractionalIdeal.mem_one_iff _).mpr ⟨a, rfl⟩
  · intro h y hy
    have := key.mpr (fun b hb => ?_) (algebraMap (𝓞 K) K y)
      ((FractionalIdeal.mem_coeIdeal _).mpr ⟨y, hy, rfl⟩)
    · obtain ⟨z, hz⟩ := (FractionalIdeal.mem_one_iff _).mp this
      exact ⟨z, hz⟩
    · obtain ⟨b', rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hb
      simpa [Algebra.traceForm_apply] using h b'
variable {K}
def localInvDifferent (v : HeightOneSpectrum (𝓞 K)) : AddSubgroup (v.adicCompletion K) where
  carrier := {x | ∀ y ∈ differentIdeal ℤ (𝓞 K),
    x * ((algebraMap (𝓞 K) K y : K) : v.adicCompletion K) ∈ v.adicCompletionIntegers K}
  zero_mem' := fun y _ => by
    rw [zero_mul]
    exact zero_mem _
  add_mem' := fun ha hb y hy => by
    rw [add_mul]
    exact add_mem (ha y hy) (hb y hy)
  neg_mem' := fun ha y hy => by
    rw [neg_mul]
    exact neg_mem (ha y hy)
theorem coe_algebraMap_mem_adicCompletionIntegers (v : HeightOneSpectrum (𝓞 K)) (y : 𝓞 K) :
    ((algebraMap (𝓞 K) K y : K) : v.adicCompletion K) ∈ v.adicCompletionIntegers K := by
  rw [coe_mem_adicCompletionIntegers_iff, valuation_of_algebraMap]
  exact v.intValuation_le_one y
theorem coe_mul_adicCompletion (v : HeightOneSpectrum (𝓞 K)) (a b : K) :
    ((a * b : K) : v.adicCompletion K) = (a : v.adicCompletion K) * (b : v.adicCompletion K) := by
  have hc : ∀ z : K, (z : v.adicCompletion K) = algebraMap K (v.adicCompletion K) z :=
    fun z => by simp [algebraMap_adicCompletion]
  rw [hc, hc, hc, map_mul]
theorem mem_localInvDifferent_of_mem {v : HeightOneSpectrum (𝓞 K)} {x : v.adicCompletion K}
    (hx : x ∈ v.adicCompletionIntegers K) : x ∈ localInvDifferent v :=
  fun y _ => mul_mem hx (coe_algebraMap_mem_adicCompletionIntegers v y)
theorem coe_mem_localInvDifferent_iff (v : HeightOneSpectrum (𝓞 K)) (k : K) :
    (k : v.adicCompletion K) ∈ localInvDifferent v ↔
      ∀ y ∈ differentIdeal ℤ (𝓞 K), v.valuation K (k * algebraMap (𝓞 K) K y) ≤ 1 := by
  refine forall₂_congr fun y _ => ?_
  rw [← coe_mul_adicCompletion, coe_mem_adicCompletionIntegers_iff]
theorem forall_coe_mem_localInvDifferent_iff (k : K) :
    (∀ v : HeightOneSpectrum (𝓞 K), (k : v.adicCompletion K) ∈ localInvDifferent v) ↔
      ∀ a : 𝓞 K, Algebra.trace ℚ K (k * algebraMap (𝓞 K) K a) ∈ (algebraMap ℤ ℚ).range := by
  rw [← forall_mul_mem_iff_forall_trace_mem]
  simp_rw [coe_mem_localInvDifferent_iff]
  constructor
  · intro h y hy
    exact mem_integers_of_valuation_le_one (R := 𝓞 K) K _ fun v => h v y hy
  · intro h v y hy
    obtain ⟨z, hz⟩ := h y hy
    rw [← hz, valuation_of_algebraMap]
    exact v.intValuation_le_one z
@[simp] theorem adeleRing_add_fst (x y : 𝔸[K]) : (x + y).1 = x.1 + y.1 := rfl
@[simp] theorem adeleRing_add_snd (x y : 𝔸[K]) : (x + y).2 = x.2 + y.2 := rfl
@[simp] theorem adeleRing_sub_fst (x y : 𝔸[K]) : (x - y).1 = x.1 - y.1 := rfl
@[simp] theorem adeleRing_sub_snd (x y : 𝔸[K]) : (x - y).2 = x.2 - y.2 := rfl
@[simp] theorem adeleRing_zero_fst : (0 : 𝔸[K]).1 = 0 := rfl
@[simp] theorem adeleRing_zero_snd : (0 : 𝔸[K]).2 = 0 := rfl
@[simp] theorem adeleRing_algebraMap_fst (k : K) :
    (algebraMap K 𝔸[K] k).1 = algebraMap K (InfiniteAdeleRing K) k := rfl
@[simp] theorem adeleRing_algebraMap_snd (k : K) :
    (algebraMap K 𝔸[K] k).2 = algebraMap K (FiniteAdeleRing (𝓞 K) K) k := rfl
variable (K) in

def finiteInvDifferent : AddSubgroup (FiniteAdeleRing (𝓞 K) K) where
  carrier := {a | ∀ v : HeightOneSpectrum (𝓞 K), a v ∈ localInvDifferent v}
  zero_mem' v := zero_mem (localInvDifferent v)
  add_mem' ha hb v := add_mem (ha v) (hb v)
  neg_mem' ha v := neg_mem (ha v)
theorem mem_finiteInvDifferent_of_mem_integralFiniteAdeles {a : FiniteAdeleRing (𝓞 K) K}
    (ha : a ∈ integralFiniteAdeles (𝓞 K) K) : a ∈ finiteInvDifferent K :=
  fun v => mem_localInvDifferent_of_mem (ha v)
theorem exists_sub_mem_finiteInvDifferent (a : FiniteAdeleRing (𝓞 K) K) :
    ∃ k : K, a - algebraMap K (FiniteAdeleRing (𝓞 K) K) k ∈ finiteInvDifferent K := by
  obtain ⟨k, hk⟩ := exists_sub_mem_integralFiniteAdeles (R := 𝓞 K) a
  exact ⟨k, mem_finiteInvDifferent_of_mem_integralFiniteAdeles hk⟩
theorem algebraMap_mem_finiteInvDifferent_iff (k : K) :
    algebraMap K (FiniteAdeleRing (𝓞 K) K) k ∈ finiteInvDifferent K ↔
      ∀ a : 𝓞 K, Algebra.trace ℚ K (k * algebraMap (𝓞 K) K a) ∈ (algebraMap ℤ ℚ).range :=
  forall_coe_mem_localInvDifferent_iff k
theorem exists_trace_eq_intCast {k : K}
    (hk : algebraMap K (FiniteAdeleRing (𝓞 K) K) k ∈ finiteInvDifferent K) :
    ∃ n : ℤ, (Algebra.trace ℚ K k : ℝ) = n := by
  obtain ⟨n, hn⟩ := (algebraMap_mem_finiteInvDifferent_iff k).mp hk 1
  refine ⟨n, ?_⟩
  rw [map_one, mul_one] at hn
  rw [← hn]
  simp
variable (K) in

def invDifferentAdeles : AddSubgroup 𝔸[K] :=
  (⊤ : AddSubgroup (InfiniteAdeleRing K)).prod (finiteInvDifferent K)
theorem fourierChar_infiniteTrace_eq (x : InfiniteAdeleRing K) (a : FiniteAdeleRing (𝓞 K) K)
    {k k' : K} (hk : a - algebraMap K _ k ∈ finiteInvDifferent K)
    (hk' : a - algebraMap K _ k' ∈ finiteInvDifferent K) :
    𝐞 (-infiniteTrace K (x - algebraMap K _ k)) = 𝐞 (-infiniteTrace K (x - algebraMap K _ k')) := by
  have hd : algebraMap K (FiniteAdeleRing (𝓞 K) K) (k' - k) ∈ finiteInvDifferent K := by
    have := sub_mem hk hk'
    rwa [sub_sub_sub_cancel_left, ← map_sub] at this
  obtain ⟨n, hn⟩ := exists_trace_eq_intCast hd
  have : -infiniteTrace K (x - algebraMap K _ k) =
      -infiniteTrace K (x - algebraMap K _ k') - n := by
    rw [← hn, ← infiniteTrace_algebraMap]
    simp only [map_sub]
    ring
  rw [this, AddChar.map_sub_eq_div, fourierChar_intCast, div_one]
variable (K) in

def adelicCharFun (x : 𝔸[K]) : Circle :=
  𝐞 (-infiniteTrace K (x.1 - algebraMap K _ (exists_sub_mem_finiteInvDifferent x.2).choose))
theorem adelicCharFun_eq (x : 𝔸[K]) {k : K}
    (hk : x.2 - algebraMap K _ k ∈ finiteInvDifferent K) :
    adelicCharFun K x = 𝐞 (-infiniteTrace K (x.1 - algebraMap K _ k)) :=
  fourierChar_infiniteTrace_eq _ _ (exists_sub_mem_finiteInvDifferent x.2).choose_spec hk
variable (K) in

def adelicChar : AddChar 𝔸[K] Circle where
  toFun := adelicCharFun K
  map_zero_eq_one' := by
    rw [adelicCharFun_eq (k := 0) 0 (by simp)]
    simp
  map_add_eq_mul' x y := by
    obtain ⟨kx, hx⟩ := exists_sub_mem_finiteInvDifferent x.2
    obtain ⟨ky, hy⟩ := exists_sub_mem_finiteInvDifferent y.2
    have hxy : (x + y).2 - algebraMap K _ (kx + ky) ∈ finiteInvDifferent K := by
      have := add_mem hx hy
      rw [map_add]
      convert this using 1
      rw [adeleRing_add_snd]
      abel
    rw [adelicCharFun_eq _ hxy, adelicCharFun_eq _ hx, adelicCharFun_eq _ hy,
      ← AddChar.map_add_eq_mul]
    congr 1
    simp only [adeleRing_add_fst, map_add, map_sub]
    ring
end
end GroundTheory.Global


