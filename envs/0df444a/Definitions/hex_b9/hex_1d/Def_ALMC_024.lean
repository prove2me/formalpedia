-- Prove2me | Definitions.hex_b9.hex_1d.Def_ALMC_024
-- name    : ALMC_024
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:46:18.748194+00:00
-- url     : https://prove2.me/theorems/b91dbacb-dbd5-599c-9a37-3e09d8f22d32
-- title:
--   Almost-linear modular composition library, part 024
-- statement:
--   Part `ALMC_024` of the formal library behind the uniform almost-linear modular-composition circuits (Zhou--Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings, Theorem 1.1): the authors' division-free arithmetic and almost-linear modular-composition Lean developments (ported to this Mathlib), flat platform circuits, postfix circuit programs and their polynomial-time generation, and computable mirrors of the circuit builders. It contains the modules `Solutions.AL.DigitEncoding`, `Solutions.AL.FiniteDigits`, `Solutions.AL.DyadicDigits`, `Solutions.AL.SourceExtraction`, `Solutions.AL.Specification`, `Solutions.AL.QuotientEvaluation`, `Solutions.AL.EncodedSource`, `Solutions.AL.MomentBoxes`, `Solutions.M.ALBase`, `Solutions.AL.Hankel`, `Solutions.AL.HankelInverse`, `Solutions.AL.HankelSolve`, `Solutions.AL.HenselBase`, `Solutions.AL.HankelMultiply`, `Solutions.AL.MomentConvolution`, `Solutions.AL.MomentConvolutionCircuit`, `Solutions.AL.MomentLift`, `Solutions.AL.MomentAction`, `Solutions.AL.HenselMomentAction`, `Solutions.AL.MomentBlocks`, `Solutions.AL.MomentIdentity`, `Solutions.AL.MomentActionCost`, `Solutions.AL.MomentLinearity`, `Solutions.AL.Padding`, `Solutions.AL.Arithmetic`, `Solutions.AL.PaddedCompositionCircuit`, `Solutions.AL.BalancedParameters`, `Solutions.AL.ParameterCost` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ALMC_007`, `Definitions.Def_ALMC_028`, `Definitions.Def_ALMC_030`.
-- source:
--   Y. Zhou and M. Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings (Theorem 1.1); authors' Lean repositories almost-linear-modular-composition-lean and division-free-arithmetic-lean (Apache-2.0); modules listed in the description

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Definitions.hex_ab.hex_d0.Def_ALMC_007
import Definitions.hex_05.hex_36.Def_ALMC_028
import Definitions.hex_fc.hex_e7.Def_ALMC_030

section
namespace AlmostLinear
namespace MixedRadix
def capacity : List ℕ → ℕ
  | [] => 1
  | d :: ds => d * capacity ds
def digits : List ℕ → ℕ → List ℕ
  | [], _ => []
  | d :: ds, e => e % d :: digits ds (e / d)
def encode : List ℕ → List ℕ → ℕ
  | d :: ds, a :: as => a + d * encode ds as
  | _, _ => 0
def Valid : List ℕ → List ℕ → Prop
  | [], [] => True
  | d :: ds, a :: as => a < d ∧ Valid ds as
  | _, _ => False
theorem encode_digits (ds : List ℕ) (e : ℕ) (he : e < capacity ds) :
    encode ds (digits ds e) = e := by
  induction ds generalizing e with
  | nil => simp_all [capacity, encode]
  | cons d ds ih =>
    have hd : 0 < d := by
      by_contra h
      simp [capacity, Nat.eq_zero_of_not_pos h] at he
    have hquot : e / d < capacity ds := by
      exact (Nat.div_lt_iff_lt_mul hd).2 (by simpa [capacity, Nat.mul_comm] using he)
    simp only [digits, encode, ih _ hquot]
    exact Nat.mod_add_div e d
theorem valid_digits (ds : List ℕ) (e : ℕ) (he : e < capacity ds) :
    Valid ds (digits ds e) := by
  induction ds generalizing e with
  | nil => trivial
  | cons d ds ih =>
    have hd : 0 < d := by
      by_contra h
      simp [capacity, Nat.eq_zero_of_not_pos h] at he
    exact ⟨Nat.mod_lt e hd,
      ih _ ((Nat.div_lt_iff_lt_mul hd).2 (by simpa [capacity, Nat.mul_comm] using he))⟩
theorem digits_encode (ds as : List ℕ) (h : Valid ds as) :
    digits ds (encode ds as) = as := by
  induction ds generalizing as with
  | nil => cases as <;> simp_all [Valid, digits]
  | cons d ds ih =>
    cases as with
    | nil => simp [Valid] at h
    | cons a as =>
      obtain ⟨ha, has⟩ := h
      have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le a) ha
      simp only [digits, encode, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
        Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt ha, zero_add, ih as has]
theorem encode_lt_capacity (ds as : List ℕ) (h : Valid ds as) :
    encode ds as < capacity ds := by
  induction ds generalizing as with
  | nil => cases as <;> simp_all [Valid, encode, capacity]
  | cons d ds ih =>
    cases as with
    | nil => simp [Valid] at h
    | cons a as =>
      obtain ⟨ha, has⟩ := h
      have hi := ih as has
      simp only [encode, capacity]
      nlinarith
theorem encode_injective_on_valid (ds as bs : List ℕ)
    (ha : Valid ds as) (hb : Valid ds bs) (h : encode ds as = encode ds bs) :
    as = bs := by
  rw [← digits_encode ds as ha, ← digits_encode ds bs hb, h]
end MixedRadix
open scoped BigOperators
variable {R ι : Type*} [CommMonoid R]
theorem digit_power_product (s : Finset ι) (a : R) (w α : ι → ℕ) :
    (∏ i ∈ s, (a ^ w i) ^ α i) = a ^ (∑ i ∈ s, w i * α i) := by
  simp only [← pow_mul, Finset.prod_pow_eq_pow_sum]
end AlmostLinear
end
section
namespace AlmostLinear
open scoped BigOperators
def digitWeights : List ℕ → List ℕ
  | [] => []
  | d :: ds => 1 :: (digitWeights ds).map (d * ·)
theorem digitWeights_length (ds : List ℕ) : (digitWeights ds).length = ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [digitWeights, ih]
def finiteWeight (ds : List ℕ) (i : Fin ds.length) : ℕ :=
  (digitWeights ds).get ⟨i.val, by rw [digitWeights_length]; exact i.isLt⟩
theorem mixedRadix_digits_length (ds : List ℕ) (e : ℕ) :
    (MixedRadix.digits ds e).length = ds.length := by
  induction ds generalizing e with
  | nil => rfl
  | cons d ds ih => simp [MixedRadix.digits, ih]
def finiteDigit (ds : List ℕ) (e : ℕ) (i : Fin ds.length) : ℕ :=
  (MixedRadix.digits ds e).get ⟨i.val, by rw [mixedRadix_digits_length]; exact i.isLt⟩
def finiteRadix (ds : List ℕ) (i : Fin ds.length) : ℕ := ds.get i
private theorem sum_fin_succ {n : ℕ} (f : Fin (n + 1) → ℕ) :
    (∑ i : Fin (n + 1), f i) = f 0 + ∑ i : Fin n, f i.succ := by
  rw [Fin.sum_univ_succ]
private theorem digitWeights_get_succ (d : ℕ) (ds : List ℕ) (i : Fin ds.length) :
    finiteWeight (d :: ds) i.succ = d * finiteWeight ds i := by
  simp [finiteWeight, digitWeights]
private theorem finiteDigit_get_succ (d : ℕ) (ds : List ℕ) (e : ℕ)
    (i : Fin ds.length) :
    finiteDigit (d :: ds) e i.succ = finiteDigit ds (e / d) i := by
  simp [finiteDigit, MixedRadix.digits]
private theorem finiteDigit_zero (d : ℕ) (ds : List ℕ) (e : ℕ) :
    finiteDigit (d :: ds) e 0 = e % d := by
  simp [finiteDigit, MixedRadix.digits]
private theorem finiteRadix_zero (d : ℕ) (ds : List ℕ) :
    finiteRadix (d :: ds) 0 = d := by
  simp [finiteRadix]
private theorem finiteRadix_succ (d : ℕ) (ds : List ℕ) (i : Fin ds.length) :
    finiteRadix (d :: ds) i.succ = finiteRadix ds i := by
  simp [finiteRadix]
theorem finiteDigits_weighted_sum (ds : List ℕ) (e : ℕ)
    (he : e < MixedRadix.capacity ds) :
    (∑ i : Fin ds.length, finiteWeight ds i * finiteDigit ds e i) = e := by
  induction ds generalizing e with
  | nil => simp only [List.length_nil, Fin.sum_univ_zero, MixedRadix.capacity] at *; omega
  | cons d ds ih =>
    have hd : 0 < d := by
      by_contra h
      simp [MixedRadix.capacity, Nat.eq_zero_of_not_pos h] at he
    have htail : e / d < MixedRadix.capacity ds := by
      exact (Nat.div_lt_iff_lt_mul hd).2 (by simpa [MixedRadix.capacity, Nat.mul_comm] using he)
    change (∑ i : Fin (ds.length + 1),
      finiteWeight (d :: ds) i * finiteDigit (d :: ds) e i) = e
    rw [Fin.sum_univ_succ]
    simp only [finiteDigit_zero, finiteDigit_get_succ]
    rw [show finiteWeight (d :: ds) 0 = 1 by simp [finiteWeight, digitWeights]]
    simp only [digitWeights_get_succ]
    simp only [one_mul]
    calc
      e % d + (∑ i : Fin ds.length,
          d * finiteWeight ds i * finiteDigit ds (e / d) i) =
          e % d + d * (∑ i : Fin ds.length,
            finiteWeight ds i * finiteDigit ds (e / d) i) := by
              congr 1
              simp_rw [Nat.mul_assoc]
              exact (Finset.mul_sum (Finset.univ : Finset (Fin ds.length))
                (fun i : Fin ds.length => finiteWeight ds i * finiteDigit ds (e / d) i) d).symm
      _ = e := by rw [ih (e / d) htail]; exact Nat.mod_add_div e d
private theorem finiteDigit_lt_radix (ds : List ℕ) (e : ℕ)
    (he : e < MixedRadix.capacity ds) (i : Fin ds.length) :
    finiteDigit ds e i < finiteRadix ds i := by
  induction ds generalizing e with
  | nil => exact Fin.elim0 i
  | cons d ds ih =>
    have hd : 0 < d := by
      by_contra h
      simp [MixedRadix.capacity, Nat.eq_zero_of_not_pos h] at he
    have htail : e / d < MixedRadix.capacity ds := by
      exact (Nat.div_lt_iff_lt_mul hd).2 (by simpa [MixedRadix.capacity, Nat.mul_comm] using he)
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [finiteDigit_zero, finiteRadix_zero]
      exact Nat.mod_lt _ hd
    · rw [finiteDigit_get_succ, finiteRadix_succ]
      exact ih (e / d) htail j
theorem finiteDigits_sum_le (ds : List ℕ) (e : ℕ)
    (he : e < MixedRadix.capacity ds) :
    (∑ i : Fin ds.length, finiteDigit ds e i) ≤
      ∑ i : Fin ds.length, (finiteRadix ds i - 1) := by
  apply Finset.sum_le_sum
  intro i hi
  have hlt := finiteDigit_lt_radix ds e he i
  omega
end AlmostLinear
end
section
namespace AlmostLinear
def dyadicRadices (es : List ℕ) : List ℕ := es.map (fun e => 2 ^ e)
theorem dyadicRadices_length (es : List ℕ) : (dyadicRadices es).length = es.length := by
  simp [dyadicRadices]
def dyadicWeightExponent (es : List ℕ) (i : Fin (dyadicRadices es).length) : ℕ :=
  (es.take i.val).sum
theorem dyadicRadices_capacity (es : List ℕ) :
    MixedRadix.capacity (dyadicRadices es) = 2 ^ es.sum := by
  induction es with
  | nil => simp [dyadicRadices, MixedRadix.capacity]
  | cons e es ih =>
    simp only [dyadicRadices, List.map_cons, MixedRadix.capacity, List.sum_cons]
    calc
      2 ^ e * MixedRadix.capacity (dyadicRadices es) = 2 ^ e * 2 ^ es.sum := by rw [ih]
      _ = 2 ^ (e + es.sum) := (Nat.pow_add _ _ _).symm
theorem dyadicWeightExponent_le_sum (es : List ℕ)
    (i : Fin (dyadicRadices es).length) :
    dyadicWeightExponent es i ≤ es.sum := by
  rw [dyadicWeightExponent]
  have h := List.sum_take_add_sum_drop es i.val
  omega
theorem finiteWeight_dyadicRadices (es : List ℕ)
    (i : Fin (dyadicRadices es).length) :
    finiteWeight (dyadicRadices es) i = 2 ^ dyadicWeightExponent es i := by
  induction es with
  | nil => exact Fin.elim0 i
  | cons e es ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [dyadicWeightExponent, finiteWeight, digitWeights, dyadicRadices]
    · have hw : finiteWeight (dyadicRadices (e :: es)) j.succ =
          2 ^ e * finiteWeight (dyadicRadices es) j := by
        simp [finiteWeight, digitWeights, dyadicRadices]
      rw [hw, ih j]
      simp [dyadicWeightExponent, dyadicRadices, Nat.pow_add]
end AlmostLinear
end
section
namespace AlmostLinear
open Polynomial
open scoped BigOperators
variable {R ι κ : Type*} [CommRing R]
noncomputable def deformation (u b : R) : R[X] := C u + C b * X
theorem deformation_natDegree (u b : R) : (deformation u b).natDegree ≤ 1 := by
  apply natDegree_add_le_of_degree_le
  · simp
  · simpa using natDegree_C_mul_X_pow_le b 1
@[simp] theorem deformation_coeff_one (u b : R) : (deformation u b).coeff 1 = b := by
  simp [deformation]
@[simp] theorem deformation_coeff_zero (u b : R) : (deformation u b).coeff 0 = u := by
  simp [deformation]
theorem coeff_prod_sum (s : Finset ι) (p : ι → R[X]) (d : ι → ℕ)
    (h : ∀ i ∈ s, (p i).natDegree ≤ d i) :
    (∏ i ∈ s, p i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (p i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    rw [coeff_mul_add_eq_of_natDegree_le (h i (Finset.mem_insert_self _ _))]
    · rw [ih (fun j hj => h j (Finset.mem_insert_of_mem hj))]
    · exact (natDegree_prod_le s p).trans
        (Finset.sum_le_sum fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem deformation_product_top (s : Finset ι) (u b : ι → R) (α : ι → ℕ) :
    (∏ i ∈ s, deformation (u i) (b i) ^ α i).coeff (∑ i ∈ s, α i) =
      ∏ i ∈ s, b i ^ α i := by
  rw [coeff_prod_sum s _ α]
  · apply Finset.prod_congr rfl
    intro i _
    simpa using (coeff_pow_of_natDegree_le (m := α i) (deformation_natDegree (u i) (b i)))
  · intro i _
    exact natDegree_pow_le.trans (by simpa using
      (Nat.mul_le_mul_left (α i) (deformation_natDegree (u i) (b i))))
theorem aligned_summand (s : Finset ι) (u b : ι → R) (α : ι → ℕ)
    (g : R) (D : ℕ) (h : ∑ i ∈ s, α i ≤ D) :
    (C g * (X ^ (D - ∑ i ∈ s, α i) *
      ∏ i ∈ s, deformation (u i) (b i) ^ α i)).coeff D =
      g * ∏ i ∈ s, b i ^ α i := by
  rw [coeff_C_mul, coeff_X_pow_mul', if_pos (Nat.sub_le _ _)]
  rw [Nat.sub_sub_self h, deformation_product_top]
theorem source_extraction (s : Finset ι) (terms : Finset κ) (u b : ι → R)
    (α : κ → ι → ℕ) (g : κ → R) (D : ℕ)
    (h : ∀ e ∈ terms, ∑ i ∈ s, α e i ≤ D) :
    (∑ e ∈ terms, C (g e) * (X ^ (D - ∑ i ∈ s, α e i) *
      ∏ i ∈ s, deformation (u i) (b i) ^ α e i)).coeff D =
        ∑ e ∈ terms, g e * ∏ i ∈ s, b i ^ α e i := by
  simp only [finsetSum_coeff]
  exact Finset.sum_congr rfl fun e he => aligned_summand s u b (α e) (g e) D (h e he)
theorem coeff_remainder_X_pow (p : R[X]) (L k : ℕ) (hk : k < L) :
    (p %ₘ (X : R[X]) ^ L).coeff k = p.coeff k := by
  have h := (X_pow_dvd_iff.mp (dvd_modByMonic_sub p ((X : R[X]) ^ L))) k hk
  simpa only [coeff_sub, sub_eq_zero] using h
end AlmostLinear
end
section
namespace AlmostLinear
open Polynomial
variable {R S : Type*} [CommRing R] [CommRing S]
noncomputable def modularComposition (f a g : R[X]) : R[X] :=
  g.comp a %ₘ f
theorem remainder_of_dvd (p f F : R[X]) (hf : f.Monic) (hdiv : f ∣ F) :
    (p %ₘ F) %ₘ f = p %ₘ f := by
  exact modByMonic_eq_of_dvd_sub hf (hdiv.trans (dvd_modByMonic_sub p F))
theorem padded_monic (f : R[X]) (hf : f.Monic) (k : ℕ) :
    ((X : R[X]) ^ k * f).Monic :=
  (monic_X_pow k).mul hf
theorem padded_modularComposition (f a g : R[X]) (hf : f.Monic) (k : ℕ) :
    modularComposition ((X : R[X]) ^ k * f) a g %ₘ f =
      modularComposition f a g := by
  exact remainder_of_dvd _ _ _ hf (dvd_mul_left _ _)
theorem map_modularComposition (φ : R →+* S) (f a g : R[X]) (hf : f.Monic) :
    (modularComposition f a g).map φ =
      modularComposition (f.map φ) (a.map φ) (g.map φ) := by
  simp only [modularComposition, map_modByMonic φ hf, map_comp]
end AlmostLinear
end
section
namespace AlmostLinear
open Polynomial
open scoped BigOperators
variable {R B ι : Type*} [CommRing R] [CommRing B]
noncomputable def sourceValue (g : R[X]) (φ : R →+* B) (a : B)
    (s : Finset ι) (u : ι → B) (w : ι → ℕ) (α : ℕ → ι → ℕ) (D : ℕ) : B[X] :=
  ∑ e ∈ g.support, C (φ (g.coeff e)) * (X ^ (D - ∑ i ∈ s, α e i) *
    ∏ i ∈ s, deformation (u i) (a ^ w i) ^ α e i)
theorem sourceValue_coeff (g : R[X]) (φ : R →+* B) (a : B)
    (s : Finset ι) (u : ι → B) (w : ι → ℕ) (α : ℕ → ι → ℕ) (D : ℕ)
    (hdigits : ∀ e ∈ g.support, ∑ i ∈ s, w i * α e i = e)
    (hdegree : ∀ e ∈ g.support, ∑ i ∈ s, α e i ≤ D) :
    (sourceValue g φ a s u w α D).coeff D = g.eval₂ φ a := by
  rw [sourceValue, source_extraction s g.support u (fun i => a ^ w i) α
    (fun e => φ (g.coeff e)) D hdegree, eval₂_eq_sum, sum_def]
  apply Finset.sum_congr rfl
  intro e he
  rw [digit_power_product, hdigits e he]
theorem sourceValue_truncated_coeff (g : R[X]) (φ : R →+* B) (a : B)
    (s : Finset ι) (u : ι → B) (w : ι → ℕ) (α : ℕ → ι → ℕ) (D : ℕ)
    (hdigits : ∀ e ∈ g.support, ∑ i ∈ s, w i * α e i = e)
    (hdegree : ∀ e ∈ g.support, ∑ i ∈ s, α e i ≤ D) :
    (sourceValue g φ a s u w α D %ₘ (X : B[X]) ^ (D + 1)).coeff D = g.eval₂ φ a := by
  rw [coeff_remainder_X_pow _ _ _ (Nat.lt_succ_self D)]
  exact sourceValue_coeff g φ a s u w α D hdigits hdegree
theorem eval₂_mk_eq_mk_comp (F a g : R[X]) :
    g.eval₂ (algebraMap R (AdjoinRoot F)) (AdjoinRoot.mk F a) =
      AdjoinRoot.mk F (g.comp a) := by
  rw [← AdjoinRoot.aeval_eq (g.comp a), aeval_comp, AdjoinRoot.aeval_eq]
  rfl
theorem sourceValue_modularComposition (F a g : R[X]) (hf : F.Monic)
    (s : Finset ι) (w : ι → ℕ) (α : ℕ → ι → ℕ) (D : ℕ)
    (hdigits : ∀ e ∈ g.support, ∑ i ∈ s, w i * α e i = e)
    (hdegree : ∀ e ∈ g.support, ∑ i ∈ s, α e i ≤ D) :
    AdjoinRoot.modByMonicHom hf
      ((sourceValue g (algebraMap R (AdjoinRoot F)) (AdjoinRoot.mk F a) s
        (fun i => AdjoinRoot.root F ^ w i) w α D %ₘ
          (X : (AdjoinRoot F)[X]) ^ (D + 1)).coeff D) =
      modularComposition F a g := by
  rw [sourceValue_truncated_coeff _ _ _ _ _ _ _ _ hdigits hdegree,
    eval₂_mk_eq_mk_comp, AdjoinRoot.modByMonicHom_mk]
  rfl
end AlmostLinear
end
section
namespace AlmostLinear
open Polynomial
open scoped BigOperators
variable {R B ι : Type*} [CommRing R] [CommRing B]
def digitDegree (ds : List ℕ) : ℕ :=
  ∑ i : Fin ds.length, (finiteRadix ds i - 1)
def digitPrecision (ds : List ℕ) : ℕ := digitDegree ds + 1
theorem encodedSourceValue_truncated_coeff (g : R[X]) (φ : R →+* B) (a : B)
    (ds : List ℕ) (u : Fin ds.length → B)
    (hbound : ∀ e ∈ g.support, e < MixedRadix.capacity ds) :
    (sourceValue g φ a (Finset.univ : Finset (Fin ds.length)) u
      (finiteWeight ds) (fun e i => finiteDigit ds e i) (digitDegree ds) %ₘ
        (X : B[X]) ^ digitPrecision ds).coeff (digitDegree ds) = g.eval₂ φ a := by
  have hdigits : ∀ e ∈ g.support,
      ∑ i ∈ (Finset.univ : Finset (Fin ds.length)),
        finiteWeight ds i * finiteDigit ds e i = e := by
    intro e he
    simpa using finiteDigits_weighted_sum ds e (hbound e he)
  have hdegree : ∀ e ∈ g.support,
      ∑ i ∈ (Finset.univ : Finset (Fin ds.length)), finiteDigit ds e i ≤ digitDegree ds := by
    intro e he
    simpa [digitDegree] using finiteDigits_sum_le ds e (hbound e he)
  simpa [digitPrecision] using
    sourceValue_truncated_coeff g φ a (Finset.univ : Finset (Fin ds.length)) u
      (finiteWeight ds) (fun e i => finiteDigit ds e i) (digitDegree ds) hdigits hdegree
theorem encodedSourceValue_modularComposition (F a g : R[X]) (hf : F.Monic)
    (ds : List ℕ)
    (hbound : ∀ e ∈ g.support, e < MixedRadix.capacity ds) :
    AdjoinRoot.modByMonicHom hf
      ((sourceValue g (algebraMap R (AdjoinRoot F)) (AdjoinRoot.mk F a)
        (Finset.univ : Finset (Fin ds.length))
        (fun i => AdjoinRoot.root F ^ finiteWeight ds i) (finiteWeight ds)
        (fun e i => finiteDigit ds e i) (digitDegree ds) %ₘ
          (X : (AdjoinRoot F)[X]) ^ digitPrecision ds).coeff (digitDegree ds)) =
      modularComposition F a g := by
  have hdigits : ∀ e ∈ g.support,
      ∑ i ∈ (Finset.univ : Finset (Fin ds.length)),
        finiteWeight ds i * finiteDigit ds e i = e := by
    intro e he
    simpa using finiteDigits_weighted_sum ds e (hbound e he)
  have hdegree : ∀ e ∈ g.support,
      ∑ i ∈ (Finset.univ : Finset (Fin ds.length)), finiteDigit ds e i ≤ digitDegree ds := by
    intro e he
    simpa [digitDegree] using finiteDigits_sum_le ds e (hbound e he)
  simpa [digitPrecision] using
    sourceValue_modularComposition F a g hf (Finset.univ : Finset (Fin ds.length))
      (finiteWeight ds) (fun e i => finiteDigit ds e i) (digitDegree ds) hdigits hdegree
end AlmostLinear
end
section
namespace AlmostLinear
def digitBox (ds : List ℕ) : Finset (List ℕ) :=
  (Finset.range (MixedRadix.capacity ds)).image (MixedRadix.digits ds)
theorem mem_digitBox_iff (ds γ : List ℕ) :
    γ ∈ digitBox ds ↔ MixedRadix.Valid ds γ := by
  classical
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨e, he, rfl⟩
    exact MixedRadix.valid_digits ds e (Finset.mem_range.mp he)
  · intro hγ
    apply Finset.mem_image.mpr
    refine ⟨MixedRadix.encode ds γ, Finset.mem_range.mpr
      (MixedRadix.encode_lt_capacity ds γ hγ), ?_⟩
    exact MixedRadix.digits_encode ds γ hγ
theorem digitBox_card (ds : List ℕ) : (digitBox ds).card = MixedRadix.capacity ds := by
  classical
  unfold digitBox
  rw [Finset.card_image_iff.mpr ?_]
  · simp
  · intro a ha b hb hab
    have ha' : a < MixedRadix.capacity ds := Finset.mem_range.mp ha
    have hb' : b < MixedRadix.capacity ds := Finset.mem_range.mp hb
    have h := congrArg (MixedRadix.encode ds) hab
    rw [MixedRadix.encode_digits ds a ha', MixedRadix.encode_digits ds b hb'] at h
    exact h
theorem valid_length_eq (ds γ : List ℕ) (h : MixedRadix.Valid ds γ) :
    γ.length = ds.length := by
  induction ds generalizing γ with
  | nil => cases γ <;> simp_all [MixedRadix.Valid]
  | cons d ds ih =>
    cases γ with
    | nil => simp [MixedRadix.Valid] at h
    | cons a γ =>
      simp only [MixedRadix.Valid] at h
      simpa using congrArg Nat.succ (ih γ h.2)
theorem valid_le_radix_sub_one (ds γ : List ℕ) (h : MixedRadix.Valid ds γ) :
    List.Forall₂ (· ≤ ·) γ (ds.map (· - 1)) := by
  induction ds generalizing γ with
  | nil => cases γ <;> simp_all [MixedRadix.Valid]
  | cons d ds ih =>
    cases γ with
    | nil => simp [MixedRadix.Valid] at h
    | cons a γ =>
      simp only [MixedRadix.Valid, List.map_cons, List.forall₂_cons] at h ⊢
      exact ⟨by omega, ih γ h.2⟩
theorem digitBox_length (ds γ : List ℕ) (h : γ ∈ digitBox ds) :
    γ.length = ds.length :=
  valid_length_eq ds γ ((mem_digitBox_iff ds γ).mp h)
theorem digitBox_le_radix_sub_one (ds γ : List ℕ) (h : γ ∈ digitBox ds) :
    List.Forall₂ (· ≤ ·) γ (ds.map (· - 1)) :=
  valid_le_radix_sub_one ds γ ((mem_digitBox_iff ds γ).mp h)
end AlmostLinear
end
section
namespace AlmostLinearModComp.Composition.PF
open AlmostLinear
instance instSigmaFin (m : ℕ) (T : Fin m → Type) [∀ i, HasEnum (T i)] :
    HasEnum (Σ i : Fin m, T i) :=
  ⟨_, (Equiv.sigmaCongrRight fun i => en (T i)).trans finSigmaFinEquiv⟩
@[simp] theorem card_sigmaFin (m : ℕ) (T : Fin m → Type) [∀ i, HasEnum (T i)] :
    HasEnum.card (Σ i : Fin m, T i) = ∑ i : Fin m, HasEnum.card (T i) := rfl
theorem en_sigmaFin (m : ℕ) (T : Fin m → Type) [∀ i, HasEnum (T i)] (i : Fin m) (t : T i) :
    (en (Σ i : Fin m, T i) ⟨i, t⟩).val =
      ∑ k : Fin i.val, HasEnum.card (T (Fin.castLE i.2.le k)) + (en (T i) t).val := by
  show (finSigmaFinEquiv (⟨i, en (T i) t⟩ : (i : Fin m) × Fin (HasEnum.card (T i)))).val = _
  rw [finSigmaFinEquiv_apply]
def digitBoxEquiv (ds : List ℕ) : ↥(digitBox ds) ≃ Fin (MixedRadix.capacity ds) where
  toFun γ := ⟨MixedRadix.encode ds γ.1, MixedRadix.encode_lt_capacity ds γ.1
    ((mem_digitBox_iff ds γ.1).mp γ.2)⟩
  invFun e := ⟨MixedRadix.digits ds e.1, (mem_digitBox_iff _ _).mpr (MixedRadix.valid_digits ds e.1 e.2)⟩
  left_inv γ := by
    apply Subtype.ext
    exact MixedRadix.digits_encode ds γ.1 ((mem_digitBox_iff ds γ.1).mp γ.2)
  right_inv e := by
    apply Fin.ext
    exact MixedRadix.encode_digits ds e.1 e.2
instance instDigitBox (ds : List ℕ) : HasEnum ↥(digitBox ds) := ⟨_, digitBoxEquiv ds⟩
@[simp] theorem card_digitBox (ds : List ℕ) :
    HasEnum.card ↥(digitBox ds) = MixedRadix.capacity ds := rfl
@[simp] theorem en_digitBox (ds : List ℕ) (γ : ↥(digitBox ds)) :
    (en ↥(digitBox ds) γ).val = MixedRadix.encode ds γ.1 := rfl
@[simp] theorem en_digitBox_symm (ds : List ℕ) (k : Fin (HasEnum.card ↥(digitBox ds))) :
    ((en ↥(digitBox ds)).symm k).1 = MixedRadix.digits ds k.1 := rfl
end AlmostLinearModComp.Composition.PF
end
section
namespace AlmostLinear
open Polynomial Matrix
open scoped BigOperators
variable {R : Type*} [CommRing R]
noncomputable def hankel (F : R[X]) (N : ℕ) : Matrix (Fin N) (Fin N) R :=
  fun i j => ((X : R[X]) ^ (i.val + j.val) %ₘ F).coeff (N - 1)
theorem hankel_entry_of_lt (F : R[X]) (hf : F.Monic) (N : ℕ)
    (hdeg : F.natDegree = N) (i j : Fin N) (hij : i.val + j.val < N) :
    hankel F N i j = if i.val + j.val = N - 1 then 1 else 0 := by
  nontriviality R
  have hrem : ((X : R[X]) ^ (i.val + j.val)) %ₘ F = X ^ (i.val + j.val) := by
    apply (modByMonic_eq_self_iff hf).mpr
    rw [degree_X_pow, degree_eq_natDegree hf.ne_zero, hdeg]
    exact_mod_cast hij
  simp only [hankel, hrem, coeff_X_pow]
  simp [eq_comm]
theorem reversed_hankel_lowerTriangular (F : R[X]) (hf : F.Monic) (N : ℕ)
    (hdeg : F.natDegree = N) :
    ((hankel F N).submatrix id Fin.revPerm).BlockTriangular OrderDual.toDual := by
  intro i j hij
  change i < j at hij
  change hankel F N i j.rev = 0
  have hlt : i.val + j.rev.val < N := by simp only [Fin.val_rev]; omega
  rw [hankel_entry_of_lt F hf N hdeg i j.rev hlt, if_neg]
  simp only [Fin.val_rev]
  omega
theorem reversed_hankel_diagonal (F : R[X]) (hf : F.Monic) (N : ℕ)
    (hdeg : F.natDegree = N) (i : Fin N) :
    (hankel F N).submatrix id Fin.revPerm i i = 1 := by
  change hankel F N i i.rev = 1
  have heq : i.val + i.rev.val = N - 1 := by simp only [Fin.val_rev]; omega
  rw [hankel_entry_of_lt F hf N hdeg i i.rev (by omega), if_pos heq]
theorem reversed_hankel_det (F : R[X]) (hf : F.Monic) (N : ℕ)
    (hdeg : F.natDegree = N) :
    ((hankel F N).submatrix id Fin.revPerm).det = 1 := by
  rw [Matrix.det_of_lowerTriangular _ (reversed_hankel_lowerTriangular F hf N hdeg)]
  simp only [reversed_hankel_diagonal F hf N hdeg, Finset.prod_const_one]
theorem hankel_isUnit (F : R[X]) (hf : F.Monic) (N : ℕ) (hdeg : F.natDegree = N) :
    IsUnit (hankel F N) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  have h := reversed_hankel_det F hf N hdeg
  rw [Matrix.det_permute'] at h
  exact IsUnit.of_mul_eq_one_right _ h
end AlmostLinear
end
section
namespace AlmostLinear
open Polynomial Matrix
open DivisionFree DivisionFree.PolynomialArithmetic
open scoped BigOperators
variable {R : Type*} [CommRing R]
noncomputable def inverseHankel (F : R[X]) (N : ℕ) : Matrix (Fin N) (Fin N) R :=
  fun i j => F.coeff (i.val + j.val + 1)
theorem coeff_divByMonic_X_pow (F : R[X]) (m k : ℕ) :
    (F /ₘ (X ^ m)).coeff k = F.coeff (k + m) := by
  have h := congrArg (fun p : R[X] => p.coeff (k + m))
    (Polynomial.modByMonic_add_div F (X ^ m))
  rw [Polynomial.coeff_add, modByMonic_X_pow_coeff,
    if_neg (by omega : ¬ k + m < m), Polynomial.coeff_X_pow_mul] at h
  simpa only [zero_add] using h
private theorem tail_polynomial (F : R[X]) (N : ℕ) (hdeg : F.natDegree = N)
    (j : ℕ) :
    vectorPolynomial N (fun k => F.coeff (k.val + j + 1)) = F /ₘ (X ^ (j + 1)) := by
  have hcoeff : (fun k : Fin N => F.coeff (k.val + j + 1)) =
      (fun k : Fin N => (F /ₘ (X ^ (j + 1))).coeff k.val) := by
    funext k
    rw [coeff_divByMonic_X_pow]
    congr 1
  rw [hcoeff]
  apply vectorPolynomial_coefficients
  intro k hk
  rw [coeff_divByMonic_X_pow]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
private theorem topCoeff_tail_product (F : R[X]) (hF : F.Monic) (N : ℕ)
    (hdeg : F.natDegree = N) (i j : Fin N) :
    ((X ^ i.val * (F /ₘ (X ^ (j.val + 1)))) %ₘ F).coeff (N - 1) =
      if i = j then 1 else 0 := by
  classical
  nontriviality R
  have hFdeg : F.degree = (N : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hF.ne_zero, hdeg]
  by_cases hij : i.val ≤ j.val
  · have hsmall : (X ^ i.val * (F /ₘ (X ^ (j.val + 1)))).degree < (N : WithBot ℕ) := by
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro k hk
      rw [Polynomial.coeff_X_pow_mul', if_pos (by have := i.isLt; omega),
        coeff_divByMonic_X_pow]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [(Polynomial.modByMonic_eq_self_iff hF).2 (by rw [hFdeg]; exact hsmall),
      Polynomial.coeff_X_pow_mul', if_pos (by have := i.isLt; omega),
      coeff_divByMonic_X_pow]
    by_cases heq : i = j
    · subst j
      rw [if_pos rfl, show N - 1 - i.val + (i.val + 1) = N by have := i.isLt; omega,
        ← hdeg, hF.coeff_natDegree]
    · rw [if_neg heq]
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hne : i.val ≠ j.val := fun h => heq (Fin.ext h)
      omega
  · have hji : j.val + 1 ≤ i.val := by omega
    let e := i.val - (j.val + 1)
    let r := F %ₘ (X ^ (j.val + 1))
    have hsplit : X ^ i.val * (F /ₘ (X ^ (j.val + 1))) =
        X ^ e * F - X ^ e * r := by
      have hpow : (X : R[X]) ^ e * X ^ (j.val + 1) = X ^ i.val := by
        rw [← pow_add]
        congr 1
        dsimp [e]
        omega
      have hdiv := Polynomial.modByMonic_add_div F (X ^ (j.val + 1))
      have hq : X ^ (j.val + 1) * (F /ₘ (X ^ (j.val + 1))) = F - r := by
        dsimp [r]
        linear_combination hdiv
      calc
        _ = X ^ e * (X ^ (j.val + 1) * (F /ₘ (X ^ (j.val + 1)))) := by
          rw [← mul_assoc, hpow]
        _ = _ := by rw [hq, mul_sub]
    have hzero (k : ℕ) (hk : i.val ≤ k) : (X ^ e * r).coeff k = 0 := by
      rw [Polynomial.coeff_X_pow_mul', if_pos (by dsimp [e]; omega)]
      dsimp [r]
      rw [modByMonic_X_pow_coeff, if_neg]
      dsimp [e]
      omega
    have hsmall : (X ^ e * r).degree < (N : WithBot ℕ) := by
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro k hk
      exact hzero k (by have := i.isLt; omega)
    rw [hsplit, Polynomial.sub_modByMonic, Polynomial.mul_self_modByMonic hF,
      (Polynomial.modByMonic_eq_self_iff hF).2 (by rw [hFdeg]; exact hsmall),
      zero_sub, Polynomial.coeff_neg, hzero (N - 1) (by have := i.isLt; omega), neg_zero,
      if_neg (by intro h; subst j; omega)]
theorem hankel_mul_inverseHankel (F : R[X]) (hF : F.Monic) (N : ℕ)
    (hdeg : F.natDegree = N) : hankel F N * inverseHankel F N = 1 := by
  classical
  let ell : R[X] →ₗ[R] R := (Polynomial.lcoeff R (N - 1)).comp (Polynomial.modByMonicHom F)
  have hell (p : R[X]) : ell p = (p %ₘ F).coeff (N - 1) := rfl
  ext i j
  change (∑ k : Fin N, hankel F N i k * inverseHankel F N k j) =
    (1 : Matrix (Fin N) (Fin N) R) i j
  calc
    _ = ∑ k : Fin N, F.coeff (k.val + j.val + 1) * ell (X ^ (i.val + k.val)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hell]
      simp only [hankel, inverseHankel]
      ring
    _ = ell (X ^ i.val * (F /ₘ (X ^ (j.val + 1)))) := by
      rw [← tail_polynomial F N hdeg j.val, vectorPolynomial,
        Polynomial.ofFn_eq_sum_monomial, Finset.mul_sum, map_sum]
      apply Finset.sum_congr rfl
      intro k _
      have hterm : X ^ i.val * monomial k.val (F.coeff (k.val + j.val + 1)) =
          F.coeff (k.val + j.val + 1) • (X : R[X]) ^ (i.val + k.val) := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul, pow_add]
        ring
      rw [hterm, map_smul]
      rfl
    _ = _ := by
      rw [hell, topCoeff_tail_product F hF N hdeg i j, Matrix.one_apply]
theorem inverseHankel_mul_hankel (F : R[X]) (hF : F.Monic) (N : ℕ)
    (hdeg : F.natDegree = N) : inverseHankel F N * hankel F N = 1 := by
  have h := congrArg Matrix.transpose (hankel_mul_inverseHankel F hF N hdeg)
  have hH : (hankel F N)ᵀ = hankel F N := by
    ext i j
    simp [hankel, Nat.add_comm]
  have hV : (inverseHankel F N)ᵀ = inverseHankel F N := by
    ext i j
    simp [inverseHankel, Nat.add_comm]
  simpa only [Matrix.transpose_mul, Matrix.transpose_one, hH, hV] using h
end AlmostLinear
end
section
namespace AlmostLinear
open Polynomial Matrix
open DivisionFree DivisionFree.PolynomialArithmetic
open scoped BigOperators
universe u
noncomputable def hankelSolveCircuit (n : ℕ) : Circuit (Bool × Fin n) (Fin n) :=
  .comp
    (.pair (.comp (.wire fun i : Fin n => (false, i)) (reverseMonicPrefix n))
      (.wire fun i : Fin n => (true, i)))
    (.comp (.wire fun j : Bool × Fin n => if j.1 then Sum.inr j.2 else Sum.inl j.2)
      (.comp (fastMultiplier.{u} n).circuit (reverseVector n)))
theorem hankelSolveCircuit_cost (n : ℕ) :
    (hankelSolveCircuit.{u} n).cost = (fastMultiplier.{u} n).cost := by
  simp [hankelSolveCircuit, reverseMonicPrefix_cost, reverseVector_cost, Multiplier.cost]
theorem hankelSolveCircuit_constantBits_le (n : ℕ) :
    (hankelSolveCircuit.{u} n).constantBits ≤
      (fastMultiplier.{u} n).circuit.constantBits + 2 := by
  have hp := reverseMonicPrefix_constantBits n
  simp only [hankelSolveCircuit, Circuit.constantBits, reverseVector_constantBits,
    Nat.zero_add, Nat.add_zero]
  omega
private theorem reflectedPrefix_coeff {R : Type*} [CommRing R]
    (n : ℕ) (a : Fin n → R) (k : ℕ) (hk : k < n) :
    (vectorPolynomial n ((reverseMonicPrefix n).eval a)).coeff k =
      (monicPolynomial n a).coeff (n - k) := by
  rw [reverseMonicPrefix_reflect_mod, modByMonic_X_pow_coeff, if_pos hk,
    Polynomial.coeff_reflect, Polynomial.revAt_le (by omega : k ≤ n)]
private theorem monicPolynomial_coeff_above {R : Type*} [CommRing R]
    (n : ℕ) (a : Fin n → R) (k : ℕ) (hk : n < k) :
    (monicPolynomial n a).coeff k = 0 := by
  rw [monicPolynomial, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    if_neg (by omega), vectorPolynomial_coeff_eq_zero_of_ge n k a (by omega), zero_add]
theorem reflectedPrefix_mul_coeff {R : Type*} [CommRing R]
    (n : ℕ) (a x : Fin n → R) (i : Fin n) :
    (vectorPolynomial n ((reverseMonicPrefix n).eval a) * vectorPolynomial n x).coeff i.rev.val =
      ∑ j : Fin n, (monicPolynomial n a).coeff (i.val + j.val + 1) * x j := by
  classical
  have hx : vectorPolynomial n x = ∑ j : Fin n, Polynomial.monomial j.val (x j) := by
    simp [vectorPolynomial, Polynomial.ofFn_eq_sum_monomial]
  rw [hx, Finset.mul_sum, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, Polynomial.coeff_mul_X_pow']
  by_cases hj : j.val ≤ i.rev.val
  · rw [if_pos hj, Polynomial.coeff_mul_C,
      reflectedPrefix_coeff n a (i.rev.val - j.val) (by have := i.rev.isLt; omega)]
    congr 2
    simp only [Fin.val_rev] at hj ⊢
    omega
  · rw [if_neg hj, monicPolynomial_coeff_above n a (i.val + j.val + 1)
      (by simp only [Fin.val_rev] at hj; have := i.isLt; omega), zero_mul]
theorem hankelSolveCircuit_eval {R : Type u} [CommRing R]
    (n : ℕ) (a x : Fin n → R) (i : Fin n) :
    (hankelSolveCircuit.{u} n).eval (fun j => if j.1 then x j.2 else a j.2) i =
      ∑ j : Fin n, (monicPolynomial n a).coeff (i.val + j.val + 1) * x j := by
  have heval : (hankelSolveCircuit.{u} n).eval (fun j => if j.1 then x j.2 else a j.2) i =
      (fastMultiplier.{u} n).circuit.eval
        (fun j : Bool × Fin n => if j.1 then x j.2 else (reverseMonicPrefix n).eval a j.2)
          i.rev := by
    simp only [hankelSolveCircuit, Circuit.eval_comp_function, Circuit.eval_pair_function,
      Circuit.eval_wire_function, Bool.false_eq_true, if_false, if_true, reverseVector_eval]
    congr 1
    funext j
    rcases j with ⟨b, j⟩
    cases b <;> rfl
  rw [heval, fastMultiplier_correct]
  simp only [Bool.false_eq_true, if_false, if_true]
  exact reflectedPrefix_mul_coeff n a x i
theorem hankelSolveCircuit_correct {R : Type u} [CommRing R]
    (n : ℕ) (a x : Fin n → R) :
    hankel (monicPolynomial n a) n *ᵥ
      ((hankelSolveCircuit.{u} n).eval (fun j => if j.1 then x j.2 else a j.2)) = x := by
  classical
  nontriviality R
  have hdeg : (monicPolynomial n a).natDegree = n :=
    Polynomial.natDegree_eq_of_degree_eq_some (monicPolynomial_degree n a)
  have heval : (hankelSolveCircuit.{u} n).eval (fun j => if j.1 then x j.2 else a j.2) =
      inverseHankel (monicPolynomial n a) n *ᵥ x := by
    funext i
    exact hankelSolveCircuit_eval n a x i
  rw [heval, Matrix.mulVec_mulVec,
    hankel_mul_inverseHankel _ (monicPolynomial_monic n a) n hdeg, Matrix.one_mulVec]
theorem hankelSolveCircuit_cost_le (n : ℕ) :
    (hankelSolveCircuit.{u} n).cost ≤
      893 * n * (Nat.log 2 (2 * n) + 1) *
        (Nat.log 2 (Nat.log 2 (2 * n) + 1) + 2) := by
  rw [hankelSolveCircuit_cost]
  exact fastMultiplier_cantor_cost_le n
theorem hankelSolveCircuit_constantBits_bound (n : ℕ) :
    (hankelSolveCircuit.{u} n).constantBits ≤ 30 * n * (Nat.log 2 (2 * n) + 1) + 2 :=
  (hankelSolveCircuit_constantBits_le n).trans
    (Nat.add_le_add_right (fastMultiplier_constantBits_le n) 2)
end AlmostLinear
end
section
namespace AlmostLinear.Hensel
open Polynomial Matrix DivisionFree DivisionFree.PolynomialArithmetic
universe u
variable {P : Type}
noncomputable def henselBase (n : ℕ) (selectModulus : Fin n → P) :
    Circuit (P ⊕ Block n 1) (Block n 1) :=
  .comp (.wire fun j : Bool × Fin n =>
      if j.1 then Sum.inr (j.2, ⟨0, by omega⟩)
      else Sum.inl (selectModulus j.2))
    (.comp (hankelSolveCircuit.{u} n) (.wire fun i : Block n 1 => i.1))
theorem henselBase_cost (n : ℕ) (selectModulus : Fin n → P) :
    (henselBase.{u} n selectModulus).cost = (hankelSolveCircuit.{u} n).cost := by
  simp [henselBase, Circuit.comp_cost, Circuit.wire_cost]
theorem henselBase_constantBits (n : ℕ) (selectModulus : Fin n → P) :
    (henselBase.{u} n selectModulus).constantBits =
      (hankelSolveCircuit.{u} n).constantBits := by
  simp [henselBase, Circuit.constantBits]
private theorem coeff0_mulVec {R : Type*} [CommRing R] {n : ℕ}
    (G : Matrix (Fin n) (Fin n) R[X]) (z : Fin n → R[X]) (i : Fin n) :
    ((G *ᵥ z) i).coeff 0 =
      ((G.map Polynomial.constantCoeff) *ᵥ (fun j => (z j).coeff 0)) i := by
  change Polynomial.constantCoeff (∑ j, G i j * z j) =
    ∑ j, Polynomial.constantCoeff (G i j) * Polynomial.constantCoeff (z j)
  simp
theorem henselBase_solves {R : Type u} [CommRing R]
    (n : ℕ) (selectModulus : Fin n → P) (G : Matrix (Fin n) (Fin n) R[X])
    (d : P → R) (b : Block n 1 → R)
    (hG : G.map Polynomial.constantCoeff =
      hankel (monicPolynomial n (d ∘ selectModulus)) n) :
    Solves G b ((henselBase.{u} n selectModulus).eval (Sum.elim d b)) := by
  let a : Fin n → R := d ∘ selectModulus
  let rhs : Fin n → R := fun i => b (i, ⟨0, by omega⟩)
  let x : Block n 1 → R := (henselBase.{u} n selectModulus).eval (Sum.elim d b)
  have hinput : (fun j : Bool × Fin n =>
      Sum.elim d b (if j.1 then Sum.inr (j.2, (⟨0, by omega⟩ : Fin 1))
        else Sum.inl (selectModulus j.2))) =
      (fun j => if j.1 then rhs j.2 else a j.2) := by
    funext j
    rcases j with ⟨bj, j⟩
    cases bj <;> simp [rhs, a]
  have hout (i : Fin n) : x (i, ⟨0, by omega⟩) =
      (hankelSolveCircuit.{u} n).eval (fun j => if j.1 then rhs j.2 else a j.2) i := by
    simp only [x, henselBase, Circuit.eval_comp_function, Circuit.eval_wire_function]
    rw [hinput]
  have hsolve := hankelSolveCircuit_correct (R := R) n a rhs
  have hxvec : (fun i => x (i, ⟨0, by omega⟩)) =
      (hankelSolveCircuit.{u} n).eval (fun j => if j.1 then rhs j.2 else a j.2) := by
    funext i
    exact hout i
  have hsys : hankel (monicPolynomial n a) n *ᵥ
      (fun i => x (i, ⟨0, by omega⟩)) = rhs := by
    rw [hxvec]
    exact hsolve
  have hxcoeff : (fun j => (polynomialBlock x j).coeff 0) =
      (fun j => x (j, ⟨0, by omega⟩)) := by
    funext j
    exact polynomialBlock_coeff x j ⟨0, by omega⟩
  have hmat (i : Fin n) : ((G.map Polynomial.constantCoeff) *ᵥ
      (fun j => (polynomialBlock x j).coeff 0)) i = rhs i := by
    rw [hG]
    rw [hxcoeff]
    simpa [a] using congrFun hsys i
  intro i
  change (Polynomial.X : R[X]) ^ 1 ∣
    polynomialBlock b i - (G *ᵥ polynomialBlock x) i
  rw [pow_one]
  apply Polynomial.X_dvd_iff.mpr
  rw [Polynomial.coeff_sub]
  rw [show (polynomialBlock b i).coeff 0 = b (i, ⟨0, by omega⟩) by
    simpa using polynomialBlock_coeff b i ⟨0, by omega⟩]
  rw [coeff0_mulVec]
  rw [hmat i]
  simp [rhs]
end AlmostLinear.Hensel
end
section
namespace AlmostLinear
open Polynomial Matrix
open DivisionFree DivisionFree.PolynomialArithmetic
universe u
noncomputable def preparedHankelProduct (n : ℕ) : Circuit (Fin n ⊕ Fin n) (Fin n) :=
  .comp (.wire fun j : Bool × Fin n =>
    if j.1 then Sum.inr j.2.rev else Sum.inl j.2) (fastMultiplier.{u} n).circuit
theorem preparedHankelProduct_cost (n : ℕ) :
    (preparedHankelProduct.{u} n).cost = (fastMultiplier.{u} n).cost := by
  simp [preparedHankelProduct, Multiplier.cost]
theorem preparedHankelProduct_constantBits (n : ℕ) :
    (preparedHankelProduct.{u} n).constantBits =
      (fastMultiplier.{u} n).circuit.constantBits := by
  simp [preparedHankelProduct, Circuit.constantBits]
theorem preparedHankelProduct_eval {R : Type u} [CommRing R]
    (n : ℕ) (v x : Fin n → R) :
    (preparedHankelProduct.{u} n).eval (Sum.elim v x) = mulVector v (reverse x) := by
  funext i
  simp only [preparedHankelProduct, Circuit.eval_comp_function, Circuit.eval_wire_function]
  have hinput : (fun j : Bool × Fin n =>
      Sum.elim v x (if j.1 then Sum.inr j.2.rev else Sum.inl j.2)) =
      (fun j : Bool × Fin n => if j.1 then x j.2.rev else v j.2) := by
    funext j
    rcases j with ⟨b, j⟩
    cases b <;> rfl
  rw [hinput, fastMultiplier_correct]
  rfl
private theorem mulVector_cancel_inverse {R : Type*} [CommRing R]
    (n : ℕ) (p v x : Fin n → R)
    (hv : (X : R[X]) ^ n ∣ 1 - vectorPolynomial n p * vectorPolynomial n v) :
    mulVector p (mulVector v x) = x := by
  apply toTruncated_injective n
  rw [toTruncated_mulVector, toTruncated_mulVector, ← mul_assoc]
  have h := AdjoinRoot.mk_eq_zero.mpr hv
  simp only [map_sub, map_one, map_mul] at h
  have hinv : toTruncated p * toTruncated v = 1 := (sub_eq_zero.mp h).symm
  rw [hinv, one_mul]
theorem hankelSolve_preparedHankelProduct {R : Type u} [CommRing R]
    (n : ℕ) (a v x : Fin n → R)
    (hv : (X : R[X]) ^ n ∣
      1 - Polynomial.reflect n (monicPolynomial n a) * vectorPolynomial n v) :
    (hankelSolveCircuit.{u} n).eval
      (fun j => if j.1 then (preparedHankelProduct.{u} n).eval (Sum.elim v x) j.2
        else a j.2) = x := by
  let p := (reverseMonicPrefix n).eval a
  have hpv : (X : R[X]) ^ n ∣ 1 - vectorPolynomial n p * vectorPolynomial n v := by
    dsimp [p]
    rw [reverseMonicPrefix_reflect_mod]
    exact (residual_mod_left_iff _ _ _).mpr hv
  have hcancel := mulVector_cancel_inverse n p v (reverse x) hpv
  funext i
  rw [hankelSolveCircuit_eval, ← reflectedPrefix_mul_coeff]
  change mulVector p ((preparedHankelProduct.{u} n).eval (Sum.elim v x)) i.rev = x i
  rw [preparedHankelProduct_eval, hcancel]
  simp [DivisionFree.PolynomialArithmetic.reverse]
theorem preparedHankelProduct_correct {R : Type u} [CommRing R]
    (n : ℕ) (a v x : Fin n → R)
    (hv : (X : R[X]) ^ n ∣
      1 - Polynomial.reflect n (monicPolynomial n a) * vectorPolynomial n v) :
    (preparedHankelProduct.{u} n).eval (Sum.elim v x) =
      hankel (monicPolynomial n a) n *ᵥ x := by
  have h := hankelSolveCircuit_correct n a
    ((preparedHankelProduct.{u} n).eval (Sum.elim v x))
  rw [hankelSolve_preparedHankelProduct n a v x hv] at h
  exact h.symm
noncomputable def hankelProductCircuit (n : ℕ) : Circuit (Fin n ⊕ Fin n) (Fin n) :=
  .comp
    (.pair
      (.comp (.wire Sum.inl) (.comp (monicPrepare.{u} n) (.wire Sum.inr)))
      (.wire Sum.inr))
    (preparedHankelProduct.{u} n)
theorem hankelProductCircuit_correct {R : Type u} [CommRing R]
    (n : ℕ) (a x : Fin n → R) :
    (hankelProductCircuit.{u} n).eval (Sum.elim a x) =
      hankel (monicPolynomial n a) n *ᵥ x := by
  simp only [hankelProductCircuit, Circuit.eval_comp_function, Circuit.eval_pair_function,
    Circuit.eval_wire_function, Sum.elim_inl, Sum.elim_inr]
  exact preparedHankelProduct_correct n a _ x (monicPrepare_inverse n a)
theorem hankelProductCircuit_cost (n : ℕ) :
    (hankelProductCircuit.{u} n).cost =
      (fastSeriesInverse.{u} n).cost + (fastMultiplier.{u} n).cost := by
  simp [hankelProductCircuit, monicPrepare_cost, preparedHankelProduct_cost]
theorem hankelProductCircuit_constantBits (n : ℕ) :
    (hankelProductCircuit.{u} n).constantBits =
      (monicPrepare.{u} n).constantBits + (fastMultiplier.{u} n).circuit.constantBits := by
  simp [hankelProductCircuit, Circuit.constantBits, preparedHankelProduct_constantBits]
theorem hankelProductCircuit_constantBits_le (n : ℕ) :
    (hankelProductCircuit.{u} n).constantBits ≤
      2 + 240 * n * (Nat.log 2 (n + 1) + 3) +
        30 * n * (Nat.log 2 (2 * n) + 1) := by
  rw [hankelProductCircuit_constantBits]
  exact Nat.add_le_add (monicPrepare_constantBits_le n) (fastMultiplier_constantBits_le n)
theorem preparedHankelProduct_cost_le (n : ℕ) :
    (preparedHankelProduct.{u} n).cost ≤
      893 * n * (Nat.log 2 (2 * n) + 1) *
        (Nat.log 2 (Nat.log 2 (2 * n) + 1) + 2) := by
  rw [preparedHankelProduct_cost]
  exact fastMultiplier_cantor_cost_le n
theorem hankelProductCircuit_cost_le (n : ℕ) :
    (hankelProductCircuit.{u} n).cost ≤
      8041 * n * (Nat.log 2 (2 * n + 2) + 3) *
        (Nat.log 2 (Nat.log 2 (2 * n + 2) + 3) + 2) := by
  let B := Nat.log 2 (2 * n + 2) + 3
  let W := B * (Nat.log 2 B + 2)
  have ha : Nat.log 2 (n + 1) + 3 ≤ B := by
    have h := Nat.log_mono_right (b := 2) (show n + 1 ≤ 2 * n + 2 by omega)
    dsimp [B]; omega
  have hb : Nat.log 2 (2 * n) + 1 ≤ B := by
    have h := Nat.log_mono_right (b := 2) (show 2 * n ≤ 2 * n + 2 by omega)
    dsimp [B]; omega
  have hwa : (Nat.log 2 (n + 1) + 3) *
      (Nat.log 2 (Nat.log 2 (n + 1) + 3) + 2) ≤ W := by
    exact Nat.mul_le_mul ha (Nat.add_le_add_right (Nat.log_mono_right ha) 2)
  have hwb : (Nat.log 2 (2 * n) + 1) *
      (Nat.log 2 (Nat.log 2 (2 * n) + 1) + 2) ≤ W := by
    exact Nat.mul_le_mul hb (Nat.add_le_add_right (Nat.log_mono_right hb) 2)
  have hi := fastSeriesInverse_cantor_cost_le.{u} n
  have hm := fastMultiplier_cantor_cost_le.{u} n
  have hi' : (fastSeriesInverse.{u} n).cost ≤ 7148 * n * W := by
    calc
      _ ≤ 7148 * n * ((Nat.log 2 (n + 1) + 3) *
          (Nat.log 2 (Nat.log 2 (n + 1) + 3) + 2)) := by simpa [Nat.mul_assoc] using hi
      _ ≤ _ := Nat.mul_le_mul_left (7148 * n) hwa
  have hm' : (fastMultiplier.{u} n).cost ≤ 893 * n * W := by
    calc
      _ ≤ 893 * n * ((Nat.log 2 (2 * n) + 1) *
          (Nat.log 2 (Nat.log 2 (2 * n) + 1) + 2)) := by simpa [Nat.mul_assoc] using hm
      _ ≤ _ := Nat.mul_le_mul_left (893 * n) hwb
  rw [hankelProductCircuit_cost]
  have h : (fastSeriesInverse.{u} n).cost + (fastMultiplier.{u} n).cost ≤
      8041 * n * W := by nlinarith [hi', hm']
  simpa [W, B, Nat.mul_assoc] using h
end AlmostLinear
end
section
namespace AlmostLinear
open Polynomial
open scoped BigOperators
variable {R : Type*} [CommRing R]
noncomputable def encodedPolynomial {ι : Type*} (s : Finset ι) (f : ι → R) (e : ι → ℕ) : R[X] :=
  ∑ i ∈ s, Polynomial.C (f i) * X ^ (e i)
private theorem coeff_encodedTerm (a b k : ℕ) (x y : R) :
    (Polynomial.C x * X ^ a * (Polynomial.C y * X ^ b)).coeff k =
      if a + b = k then x * y else 0 := by
  rw [C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial]
  simp [monomial_mul_monomial, coeff_monomial]
theorem coeff_encodedPolynomial_mul {ι κ : Type*}
    (s : Finset ι) (t : Finset κ) (f : ι → R) (g : κ → R)
    (e : ι → ℕ) (d : κ → ℕ) (k : ℕ) :
    (encodedPolynomial s f e * encodedPolynomial t g d).coeff k =
      ∑ i ∈ s, ∑ j ∈ t,
        if e i + d j = k then f i * g j else 0 := by
  classical
  unfold encodedPolynomial
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  simp only [← lcoeff_apply, map_sum]
  simp only [lcoeff_apply]
  simp_rw [coeff_encodedTerm]
def digitAdd : List ℕ → List ℕ → List ℕ
  | a :: as, b :: bs => (a + b) :: digitAdd as bs
  | _, _ => []
def digitSub : List ℕ → List ℕ → List ℕ
  | a :: as, b :: bs => (a - b) :: digitSub as bs
  | _, _ => []
noncomputable def reversedMomentKernel (ds c : List ℕ)
    (moments : Finset (List ℕ)) (M : List ℕ → R) : R[X] :=
  encodedPolynomial moments M (fun gamma => MixedRadix.encode ds (digitSub c gamma))
noncomputable def encodedInputPolynomial {κ : Type*} (ds : List ℕ)
    (inputs : Finset κ) (x : κ → R) (eta : κ → List ℕ) : R[X] :=
  encodedPolynomial inputs x (fun beta => MixedRadix.encode ds (eta beta))
def doubleLast : List ℕ → List ℕ
  | [] => []
  | [a] => [2 * a]
  | a :: b :: ds => a :: doubleLast (b :: ds)
theorem doubleLast_length (xs : List ℕ) : (doubleLast xs).length = xs.length := by
  induction xs using List.rec with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b xs => simpa [doubleLast] using congrArg Nat.succ ih
theorem encode_digitAdd (ds a b : List ℕ)
    (ha : a.length = ds.length) (hb : b.length = ds.length) :
    MixedRadix.encode ds (digitAdd a b) =
      MixedRadix.encode ds a + MixedRadix.encode ds b := by
  induction ds generalizing a b with
  | nil => cases a <;> cases b <;> simp [MixedRadix.encode] at *
  | cons d ds ih =>
      cases a with
      | nil => simp at ha
      | cons a as =>
        cases b with
        | nil => simp at hb
        | cons b bs =>
          have hla : as.length = ds.length := by simp at ha; omega
          have hlb : bs.length = ds.length := by simp at hb; omega
          simp only [digitAdd, MixedRadix.encode]
          rw [ih as bs hla hlb]
          ring
private theorem digitSub_add_right (a b : List ℕ)
    (h : List.Forall₂ (· ≤ ·) b a) : digitAdd (digitSub a b) b = a := by
  induction a generalizing b with
  | nil => cases b <;> simp [digitAdd, digitSub] at h ⊢
  | cons a as ih =>
      cases b with
      | nil => cases h
      | cons b bs =>
        simp only [List.forall₂_cons] at h
        rcases h with ⟨hhead, htail⟩
        simp [digitAdd, digitSub, Nat.sub_add_cancel hhead, ih bs htail]
private theorem digitSub_length (a b : List ℕ)
    (h : List.Forall₂ (· ≤ ·) b a) : (digitSub a b).length = a.length := by
  induction h with
  | nil => rfl
  | @cons b a bs as hhead htail ih => simp [digitSub, ih]
private theorem digitAdd_length (ds a b : List ℕ)
    (ha : a.length = ds.length) (hb : b.length = ds.length) :
    (digitAdd a b).length = ds.length := by
  induction ds generalizing a b with
  | nil => cases a <;> cases b <;> simp [digitAdd] at *
  | cons d ds ih =>
      cases a with
      | nil => simp at ha
      | cons a as =>
        cases b with
        | nil => simp at hb
        | cons b bs =>
          have hla : as.length = ds.length := by simp at ha; omega
          have hlb : bs.length = ds.length := by simp at hb; omega
          simpa [digitAdd] using congrArg Nat.succ (ih as bs hla hlb)
theorem encode_digitSub_add (ds c g : List ℕ)
    (hc : c.length = ds.length) (hg : g.length = ds.length)
    (hle : List.Forall₂ (· ≤ ·) g c) :
    MixedRadix.encode ds (digitSub c g) + MixedRadix.encode ds g =
      MixedRadix.encode ds c := by
  have hsub : digitAdd (digitSub c g) g = c := digitSub_add_right c g hle
  have hlenSub : (digitSub c g).length = ds.length := by
    rw [digitSub_length c g hle, hc]
  have hadd := encode_digitAdd ds (digitSub c g) g hlenSub hg
  rw [hsub] at hadd
  exact hadd.symm
theorem mixedRadix_reverse_collision (ds c alpha gamma eta : List ℕ)
    (hc : c.length = ds.length) (ha : alpha.length = ds.length)
    (hg : gamma.length = ds.length) (he : eta.length = ds.length)
    (hble : List.Forall₂ (· ≤ ·) gamma c)
    (hbleAlpha : List.Forall₂ (· ≤ ·) alpha c)
    (hvalidGamma : MixedRadix.Valid ds gamma)
    (hvalidSum : MixedRadix.Valid ds (digitAdd alpha eta))
    (hexp : MixedRadix.encode ds (digitSub c gamma) +
      MixedRadix.encode ds eta = MixedRadix.encode ds (digitSub c alpha)) :
    gamma = digitAdd alpha eta := by
  have hsubGamma := encode_digitSub_add ds c gamma hc hg hble
  have hsubAlpha := encode_digitSub_add ds c alpha hc ha hbleAlpha
  have hadd := encode_digitAdd ds alpha eta ha he
  have hcodes : MixedRadix.encode ds gamma =
      MixedRadix.encode ds (digitAdd alpha eta) := by omega
  exact MixedRadix.encode_injective_on_valid ds gamma (digitAdd alpha eta)
    hvalidGamma hvalidSum hcodes
theorem mixedRadix_reverse_collision_iff (ds c alpha gamma eta : List ℕ)
    (hc : c.length = ds.length) (ha : alpha.length = ds.length)
    (hg : gamma.length = ds.length) (he : eta.length = ds.length)
    (hbleGamma : List.Forall₂ (· ≤ ·) gamma c)
    (hbleAlpha : List.Forall₂ (· ≤ ·) alpha c)
    (hbleSum : List.Forall₂ (· ≤ ·) (digitAdd alpha eta) c)
    (hvalidGamma : MixedRadix.Valid ds gamma)
    (hvalidSum : MixedRadix.Valid ds (digitAdd alpha eta)) :
    (MixedRadix.encode ds (digitSub c gamma) + MixedRadix.encode ds eta =
      MixedRadix.encode ds (digitSub c alpha)) ↔ gamma = digitAdd alpha eta := by
  constructor
  · exact mixedRadix_reverse_collision ds c alpha gamma eta hc ha hg he
      hbleGamma hbleAlpha hvalidGamma hvalidSum
  · intro h
    subst gamma
    have hsubSum := encode_digitSub_add ds c (digitAdd alpha eta) hc
      (digitAdd_length ds alpha eta ha he) hbleSum
    have hsubAlpha := encode_digitSub_add ds c alpha hc ha hbleAlpha
    have hadd := encode_digitAdd ds alpha eta ha he
    omega
theorem coeff_reversedMoment_convolution {κ : Type*}
    (ds c alpha : List ℕ) (moments : Finset (List ℕ)) (inputs : Finset κ)
    (M : List ℕ → R) (x : κ → R) (eta : κ → List ℕ)
    (hc : c.length = ds.length) (ha : alpha.length = ds.length)
    (hbleAlpha : List.Forall₂ (· ≤ ·) alpha c)
    (hΓ : ∀ gamma ∈ moments,
      gamma.length = ds.length ∧ List.Forall₂ (· ≤ ·) gamma c ∧
        MixedRadix.Valid ds gamma)
    (hEta : ∀ beta ∈ inputs,
      (eta beta).length = ds.length ∧
        List.Forall₂ (· ≤ ·) (digitAdd alpha (eta beta)) c ∧
        MixedRadix.Valid ds (digitAdd alpha (eta beta)) ∧
        digitAdd alpha (eta beta) ∈ moments) :
    (encodedPolynomial moments M
        (fun gamma => MixedRadix.encode ds (digitSub c gamma)) *
      encodedPolynomial inputs x (fun beta => MixedRadix.encode ds (eta beta))).coeff
        (MixedRadix.encode ds (digitSub c alpha)) =
      ∑ beta ∈ inputs, M (digitAdd alpha (eta beta)) * x beta := by
  classical
  rw [coeff_encodedPolynomial_mul]
  rw [Finset.sum_comm]
  have hiff (gamma : List ℕ) (hg : gamma ∈ moments)
      (beta : κ) (hb : beta ∈ inputs) :
      (MixedRadix.encode ds (digitSub c gamma) +
        MixedRadix.encode ds (eta beta) =
          MixedRadix.encode ds (digitSub c alpha)) ↔
        gamma = digitAdd alpha (eta beta) := by
    have hgamma := hΓ gamma hg
    have heta := hEta beta hb
    exact mixedRadix_reverse_collision_iff ds c alpha gamma (eta beta)
      hc ha hgamma.1 heta.1 hgamma.2.1 hbleAlpha heta.2.1
      hgamma.2.2 heta.2.2.1
  calc
    (∑ beta ∈ inputs, ∑ gamma ∈ moments,
      if MixedRadix.encode ds (digitSub c gamma) +
          MixedRadix.encode ds (eta beta) =
            MixedRadix.encode ds (digitSub c alpha)
      then M gamma * x beta else 0) =
      ∑ beta ∈ inputs, ∑ gamma ∈ moments,
        if gamma = digitAdd alpha (eta beta) then M gamma * x beta else 0 := by
          apply Finset.sum_congr rfl
          intro beta hb
          apply Finset.sum_congr rfl
          intro gamma hg
          rw [if_congr (hiff gamma hg beta hb) rfl]
          rfl
    _ = ∑ beta ∈ inputs, M (digitAdd alpha (eta beta)) * x beta := by
          apply Finset.sum_congr rfl
          intro beta hb
          have hmem := (hEta beta hb).2.2.2
          simp [hmem]
end AlmostLinear
end
section
namespace AlmostLinear
open Polynomial
open DivisionFree
open DivisionFree.PolynomialArithmetic
open DivisionFree.Fourier
open scoped BigOperators
universe u
variable {R : Type u} [CommRing R]
theorem coeff_encodedPolynomial {ι : Type*} (s : Finset ι) (f : ι → R)
    (e : ι → ℕ) (k : ℕ) :
    (encodedPolynomial s f e).coeff k =
      ∑ i ∈ s, if e i = k then f i else 0 := by
  classical
  unfold encodedPolynomial
  simp only [← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_C_mul_X_pow]
  simp [eq_comm]
theorem vectorPolynomial_scatter {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ℕ) (f : ι → Fin W) (x : ι → R) :
    vectorPolynomial W ((scatter f).eval x) =
      encodedPolynomial Finset.univ x (fun i => (f i).val) := by
  classical
  apply Polynomial.ext
  intro k
  by_cases hk : k < W
  · rw [vectorPolynomial_coeff_of_lt _ _ _ hk, scatter_eval,
      coeff_encodedPolynomial]
    apply Finset.sum_congr rfl
    intro i hi
    simp [Fin.ext_iff]
  · rw [vectorPolynomial_coeff_eq_zero_of_ge _ _ _ (Nat.le_of_not_gt hk),
      coeff_encodedPolynomial]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have hne : (f i).val ≠ k := by omega
    simp [hne]
noncomputable def scatteredPairCircuit {Γ Β : Type} [Fintype Γ] [DecidableEq Γ]
    [Fintype Β] [DecidableEq Β] {W : ℕ}
    (f : Γ → Fin W) (g : Β → Fin W) :
    Circuit (Γ ⊕ Β) (Bool × Fin W) :=
  let pairScatter : Circuit (Γ ⊕ Β) (Fin W ⊕ Fin W) := .pair
    (.comp (.wire Sum.inl) (scatter f))
    (.comp (.wire Sum.inr) (scatter g))
  let selectArray : Circuit (Fin W ⊕ Fin W) (Bool × Fin W) := .comp
    (.bundle fun j : Bool × Fin W =>
      .wire fun _ : PUnit => if j.1 then Sum.inr j.2 else Sum.inl j.2)
    (.wire fun j : Bool × Fin W => (j, PUnit.unit))
  .comp pairScatter selectArray
theorem scatteredPairCircuit_eval {Γ Β : Type} [Fintype Γ] [DecidableEq Γ]
    [Fintype Β] [DecidableEq Β] {W : ℕ}
    (f : Γ → Fin W) (g : Β → Fin W) (z : Γ ⊕ Β → R)
    (b : Bool) (j : Fin W) :
    (scatteredPairCircuit f g).eval z (b, j) =
      if b then (∑ i : Β, if g i = j then z (.inr i) else 0)
      else (∑ i : Γ, if f i = j then z (.inl i) else 0) := by
  classical
  cases b <;> simp [scatteredPairCircuit, scatter_eval]
theorem scatteredPairCircuit_cost {Γ Β : Type} [Fintype Γ] [DecidableEq Γ]
    [Fintype Β] [DecidableEq Β] {W : ℕ}
    (f : Γ → Fin W) (g : Β → Fin W) :
    (scatteredPairCircuit f g).cost = Fintype.card Γ + Fintype.card Β := by
  classical
  simp [scatteredPairCircuit, scatter_cost]
theorem scatteredPairCircuit_multiplications {Γ Β : Type}
    [Fintype Γ] [DecidableEq Γ] [Fintype Β] [DecidableEq Β] {W : ℕ}
    (f : Γ → Fin W) (g : Β → Fin W) :
    (scatteredPairCircuit f g).multiplications = 0 := by
  simp [scatteredPairCircuit, scatter_multiplications]
theorem scatteredPairCircuit_constantBits {Γ Β : Type}
    [Fintype Γ] [DecidableEq Γ] [Fintype Β] [DecidableEq Β] {W : ℕ}
    (f : Γ → Fin W) (g : Β → Fin W) :
    (scatteredPairCircuit f g).constantBits = 0 := by
  simp [scatteredPairCircuit, scatter_constantBits, Circuit.constantBits]
noncomputable def momentProductCircuit (R : Type u) [CommRing R]
    {Γ Β : Type} [Fintype Γ] [DecidableEq Γ] [Fintype Β] [DecidableEq Β] (W : ℕ)
    (f : Γ → Fin W) (g : Β → Fin W) :
    Circuit (Γ ⊕ Β) (Fin (2 * W)) :=
  .comp (scatteredPairCircuit f g) (fastFullMultiplier.{u} W).circuit
theorem momentProductCircuit_cost (R : Type u) [CommRing R]
    {Γ Β : Type} [Fintype Γ] [DecidableEq Γ] [Fintype Β] [DecidableEq Β] (W : ℕ)
    (f : Γ → Fin W) (g : Β → Fin W) :
    (momentProductCircuit R W f g).cost = Fintype.card Γ + Fintype.card Β +
      (fastFullMultiplier.{u} W).cost := by
  unfold momentProductCircuit
  simp only [Circuit.comp_cost, scatteredPairCircuit_cost, FullMultiplier.cost]
theorem momentProductCircuit_multiplications (R : Type u) [CommRing R]
    {Γ Β : Type} [Fintype Γ] [DecidableEq Γ] [Fintype Β] [DecidableEq Β] (W : ℕ)
    (f : Γ → Fin W) (g : Β → Fin W) :
    (momentProductCircuit R W f g).multiplications =
      (fastFullMultiplier.{u} W).circuit.multiplications := by
  unfold momentProductCircuit
  simp only [Circuit.comp_multiplications, scatteredPairCircuit_multiplications,
    Nat.zero_add]
theorem momentProductCircuit_constantBits (R : Type u) [CommRing R]
    {Γ Β : Type} [Fintype Γ] [DecidableEq Γ] [Fintype Β] [DecidableEq Β] (W : ℕ)
    (f : Γ → Fin W) (g : Β → Fin W) :
    (momentProductCircuit R W f g).constantBits =
      (fastFullMultiplier.{u} W).circuit.constantBits := by
  unfold momentProductCircuit
  simp only [Circuit.comp_constantBits, scatteredPairCircuit_constantBits,
    Nat.zero_add]
noncomputable def momentProjectionCircuit (R : Type u) [CommRing R]
    {Γ Β A : Type} [Fintype Γ] [DecidableEq Γ] [Fintype Β] [DecidableEq Β]
    (W : ℕ) (f : Γ → Fin W) (g : Β → Fin W) (select : A → Fin (2 * W)) :
    Circuit (Γ ⊕ Β) A :=
  .comp (momentProductCircuit R W f g) (.wire select)
theorem momentProjectionCircuit_eval {Γ Β A : Type}
    [Fintype Γ] [DecidableEq Γ] [Fintype Β] [DecidableEq Β]
    (W : ℕ) (f : Γ → Fin W) (g : Β → Fin W) (select : A → Fin (2 * W))
    (z : Γ ⊕ Β → R) (a : A) :
    (momentProjectionCircuit R W f g select).eval z a =
      (momentProductCircuit R W f g).eval z (select a) := by
  simp [momentProjectionCircuit]
theorem momentProjectionCircuit_cost {Γ Β A : Type}
    [Fintype Γ] [DecidableEq Γ] [Fintype Β] [DecidableEq Β]
    (W : ℕ) (f : Γ → Fin W) (g : Β → Fin W) (select : A → Fin (2 * W)) :
    (momentProjectionCircuit R W f g select).cost =
      Fintype.card Γ + Fintype.card Β + (fastFullMultiplier.{u} W).cost := by
  simp [momentProjectionCircuit, momentProductCircuit_cost]
theorem momentProjectionCircuit_multiplications {Γ Β A : Type}
    [Fintype Γ] [DecidableEq Γ] [Fintype Β] [DecidableEq Β]
    (W : ℕ) (f : Γ → Fin W) (g : Β → Fin W) (select : A → Fin (2 * W)) :
    (momentProjectionCircuit R W f g select).multiplications =
      (fastFullMultiplier.{u} W).circuit.multiplications := by
  simp [momentProjectionCircuit, momentProductCircuit_multiplications]
theorem momentProjectionCircuit_constantBits {Γ Β A : Type}
    [Fintype Γ] [DecidableEq Γ] [Fintype Β] [DecidableEq Β]
    (W : ℕ) (f : Γ → Fin W) (g : Β → Fin W) (select : A → Fin (2 * W)) :
    (momentProjectionCircuit R W f g select).constantBits =
      (fastFullMultiplier.{u} W).circuit.constantBits := by
  simp [momentProjectionCircuit, momentProductCircuit_constantBits,
    Circuit.constantBits]
theorem momentProductCircuit_polynomial_correct {Γ Β : Type}
    [Fintype Γ] [DecidableEq Γ] [Fintype Β] [DecidableEq Β]
    (W : ℕ) (f : Γ → Fin W) (g : Β → Fin W) (z : Γ ⊕ Β → R) :
    vectorPolynomial (2 * W) ((momentProductCircuit R W f g).eval z) =
      encodedPolynomial Finset.univ (fun i => z (.inl i)) (fun i => (f i).val) *
        encodedPolynomial Finset.univ (fun i => z (.inr i)) (fun i => (g i).val) := by
  let a : Bool × Fin W → R := fun j =>
    if j.1 then (scatter g).eval (fun i => z (.inr i)) j.2
    else (scatter f).eval (fun i => z (.inl i)) j.2
  have heval : (momentProductCircuit R W f g).eval z =
      (fastFullMultiplier.{u} W).circuit.eval a := by
    funext k
    simp only [momentProductCircuit, Circuit.eval_comp]
    apply congrArg (fun v : Bool × Fin W → R =>
      (fastFullMultiplier.{u} W).circuit.eval v k)
    funext j
    rcases j with ⟨b, j⟩
    cases b <;> simp [a, scatteredPairCircuit_eval]
  rw [heval, fastFullMultiplier_correct]
  have ha0 : (fun i => a (false, i)) =
      (scatter f).eval (fun i => z (.inl i)) := by
    funext i
    simp [a]
  have ha1 : (fun i => a (true, i)) =
      (scatter g).eval (fun i => z (.inr i)) := by
    funext i
    simp [a]
  rw [ha0, ha1, vectorPolynomial_scatter W f, vectorPolynomial_scatter W g]
theorem momentProductCircuit_coeff {Γ Β : Type}
    [Fintype Γ] [DecidableEq Γ] [Fintype Β] [DecidableEq Β]
    (W : ℕ) (f : Γ → Fin W) (g : Β → Fin W) (z : Γ ⊕ Β → R)
    (k : Fin (2 * W)) :
    (momentProductCircuit R W f g).eval z k =
      (encodedPolynomial Finset.univ (fun i => z (.inl i)) (fun i => (f i).val) *
        encodedPolynomial Finset.univ (fun i => z (.inr i)) (fun i => (g i).val)).coeff k.val := by
  have h := congrArg (fun p : R[X] => p.coeff k.val)
    (momentProductCircuit_polynomial_correct W f g z)
  rw [vectorPolynomial_coeff_of_lt _ _ _ k.isLt] at h
  exact h
private theorem encodedPolynomial_add_right {ι : Type} (s : Finset ι)
    (f g : ι → R) (e : ι → ℕ) :
    encodedPolynomial s (fun i => f i + g i) e =
      encodedPolynomial s f e + encodedPolynomial s g e := by
  classical
  simp [encodedPolynomial, Finset.sum_add_distrib, add_mul]
private theorem encodedPolynomial_smul_right {ι : Type} (s : Finset ι)
    (r : R) (f : ι → R) (e : ι → ℕ) :
    encodedPolynomial s (fun i => r * f i) e =
      Polynomial.C r * encodedPolynomial s f e := by
  classical
  simp [encodedPolynomial, Finset.mul_sum, map_mul, mul_assoc]
theorem momentProductCircuit_add_right {Γ Β : Type}
    [Fintype Γ] [DecidableEq Γ] [Fintype Β] [DecidableEq Β]
    (W : ℕ) (f : Γ → Fin W) (g : Β → Fin W) (M : Γ → R)
    (x y : Β → R) (k : Fin (2 * W)) :
    (momentProductCircuit R W f g).eval (Sum.elim M (fun i => x i + y i)) k =
      (momentProductCircuit R W f g).eval (Sum.elim M x) k +
        (momentProductCircuit R W f g).eval (Sum.elim M y) k := by
  rw [momentProductCircuit_coeff, momentProductCircuit_coeff,
    momentProductCircuit_coeff]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [encodedPolynomial_add_right, mul_add, Polynomial.coeff_add]
theorem momentProductCircuit_smul_right {Γ Β : Type}
    [Fintype Γ] [DecidableEq Γ] [Fintype Β] [DecidableEq Β]
    (W : ℕ) (f : Γ → Fin W) (g : Β → Fin W) (M : Γ → R)
    (r : R) (x : Β → R) (k : Fin (2 * W)) :
    (momentProductCircuit R W f g).eval (Sum.elim M (fun i => r * x i)) k =
      r * (momentProductCircuit R W f g).eval (Sum.elim M x) k := by
  rw [momentProductCircuit_coeff, momentProductCircuit_coeff]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [encodedPolynomial_smul_right]
  have hmul :
      encodedPolynomial Finset.univ (fun i => M i) (fun i => (f i).val) *
          (Polynomial.C r * encodedPolynomial Finset.univ x (fun i => (g i).val)) =
        Polynomial.C r *
          (encodedPolynomial Finset.univ (fun i => M i) (fun i => (f i).val) *
            encodedPolynomial Finset.univ x (fun i => (g i).val)) := by ring
  rw [hmul, Polynomial.coeff_C_mul]
theorem momentProjectionCircuit_add_right {Γ Β A : Type}
    [Fintype Γ] [DecidableEq Γ] [Fintype Β] [DecidableEq Β]
    (W : ℕ) (f : Γ → Fin W) (g : Β → Fin W)
    (select : A → Fin (2 * W)) (M : Γ → R) (x y : Β → R) (a : A) :
    (momentProjectionCircuit R W f g select).eval (Sum.elim M (fun i => x i + y i)) a =
      (momentProjectionCircuit R W f g select).eval (Sum.elim M x) a +
        (momentProjectionCircuit R W f g select).eval (Sum.elim M y) a := by
  rw [momentProjectionCircuit_eval, momentProjectionCircuit_eval,
    momentProjectionCircuit_eval]
  exact momentProductCircuit_add_right W f g M x y (select a)
theorem momentProjectionCircuit_smul_right {Γ Β A : Type}
    [Fintype Γ] [DecidableEq Γ] [Fintype Β] [DecidableEq Β]
    (W : ℕ) (f : Γ → Fin W) (g : Β → Fin W)
    (select : A → Fin (2 * W)) (M : Γ → R) (r : R) (x : Β → R) (a : A) :
    (momentProjectionCircuit R W f g select).eval (Sum.elim M (fun i => r * x i)) a =
      r * (momentProjectionCircuit R W f g select).eval (Sum.elim M x) a := by
  rw [momentProjectionCircuit_eval, momentProjectionCircuit_eval]
  exact momentProductCircuit_smul_right W f g M r x (select a)
theorem momentProductCircuit_reversedConvolution {Γ Β : Type}
    [Fintype Γ] [DecidableEq Γ] [Fintype Β] [DecidableEq Β]
    (ds c alpha : List ℕ) (W : ℕ) (moments : Γ → List ℕ)
    (eta : Β → List ℕ) (targetGamma : Β → Γ)
    (M : Γ → R) (x : Β → R)
    (hc : c.length = ds.length) (ha : alpha.length = ds.length)
    (hbleAlpha : List.Forall₂ (· ≤ ·) alpha c)
    (hGamma : ∀ gamma,
      (moments gamma).length = ds.length ∧
        List.Forall₂ (· ≤ ·) (moments gamma) c ∧
        MixedRadix.Valid ds (moments gamma))
    (hGammaInj : Function.Injective moments)
    (hEta : ∀ beta,
      (eta beta).length = ds.length ∧
        List.Forall₂ (· ≤ ·) (digitAdd alpha (eta beta)) c ∧
        MixedRadix.Valid ds (digitAdd alpha (eta beta)))
    (hTarget : ∀ beta, moments (targetGamma beta) = digitAdd alpha (eta beta))
    (hWidthGamma : ∀ gamma,
      MixedRadix.encode ds (digitSub c (moments gamma)) < W)
    (hWidthEta : ∀ beta, MixedRadix.encode ds (eta beta) < W)
    (hWidthTarget : MixedRadix.encode ds (digitSub c alpha) < 2 * W) :
    (momentProductCircuit R W
      (fun gamma => ⟨MixedRadix.encode ds (digitSub c (moments gamma)),
        hWidthGamma gamma⟩)
      (fun beta => ⟨MixedRadix.encode ds (eta beta), hWidthEta beta⟩)).eval
      (Sum.elim M x)
      ⟨MixedRadix.encode ds (digitSub c alpha), hWidthTarget⟩ =
      ∑ beta : Β, M (targetGamma beta) * x beta := by
  classical
  let f : Γ → Fin W := fun gamma =>
    ⟨MixedRadix.encode ds (digitSub c (moments gamma)), hWidthGamma gamma⟩
  let g : Β → Fin W := fun beta =>
    ⟨MixedRadix.encode ds (eta beta), hWidthEta beta⟩
  have hcollision (gamma : Γ) (beta : Β) :
      (MixedRadix.encode ds (digitSub c (moments gamma)) +
        MixedRadix.encode ds (eta beta) =
          MixedRadix.encode ds (digitSub c alpha)) ↔ gamma = targetGamma beta := by
    have hg := hGamma gamma
    have he := hEta beta
    have hdigits := mixedRadix_reverse_collision_iff ds c alpha
      (moments gamma) (eta beta) hc ha hg.1 he.1 hg.2.1 hbleAlpha he.2.1
      hg.2.2 he.2.2
    constructor
    · intro h
      apply hGammaInj
      rw [hTarget]
      exact hdigits.mp h
    · intro h
      have heq : moments gamma = digitAdd alpha (eta beta) := by
        rw [h, hTarget]
      exact hdigits.mpr heq
  have hcoeff := momentProductCircuit_coeff W f g (Sum.elim M x)
    ⟨MixedRadix.encode ds (digitSub c alpha), hWidthTarget⟩
  unfold f g at hcoeff
  simp only [Sum.elim_inl, Sum.elim_inr] at hcoeff
  rw [coeff_encodedPolynomial_mul] at hcoeff
  have hsum :
      (∑ gamma : Γ, ∑ beta : Β,
        if MixedRadix.encode ds (digitSub c (moments gamma)) +
            MixedRadix.encode ds (eta beta) =
              MixedRadix.encode ds (digitSub c alpha)
        then M gamma * x beta else 0) =
        ∑ beta : Β, M (targetGamma beta) * x beta := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro beta hb
    calc
      (∑ gamma : Γ,
        if MixedRadix.encode ds (digitSub c (moments gamma)) +
            MixedRadix.encode ds (eta beta) =
              MixedRadix.encode ds (digitSub c alpha)
        then M gamma * x beta else 0) =
        ∑ gamma : Γ, if gamma = targetGamma beta then M gamma * x beta else 0 := by
          apply Finset.sum_congr rfl
          intro gamma hg
          rw [if_congr (hcollision gamma beta) rfl]
          rfl
      _ = M (targetGamma beta) * x beta := by simp
  exact hcoeff.trans hsum
noncomputable def momentProductCoefficientCircuit (R : Type u) [CommRing R]
    {Γ Β : Type} [Fintype Γ] [DecidableEq Γ] [Fintype Β] [DecidableEq Β]
    (W : ℕ) (f : Γ → Fin W) (g : Β → Fin W) (k : Fin (2 * W)) :
    Circuit (Γ ⊕ Β) PUnit :=
  .comp (momentProductCircuit R W f g)
    (.wire fun _ : PUnit => k)
theorem momentProductCoefficientCircuit_eval {Γ Β : Type}
    [Fintype Γ] [DecidableEq Γ] [Fintype Β] [DecidableEq Β]
    (W : ℕ) (f : Γ → Fin W) (g : Β → Fin W) (k : Fin (2 * W))
    (z : Γ ⊕ Β → R) :
    (momentProductCoefficientCircuit R W f g k).eval z PUnit.unit =
      (momentProductCircuit R W f g).eval z k := by
  simp [momentProductCoefficientCircuit]
theorem momentProductCoefficientCircuit_reversedConvolution {Γ Β : Type}
    [Fintype Γ] [DecidableEq Γ] [Fintype Β] [DecidableEq Β]
    (ds c alpha : List ℕ) (W : ℕ) (moments : Γ → List ℕ)
    (eta : Β → List ℕ) (targetGamma : Β → Γ)
    (M : Γ → R) (x : Β → R)
    (hc : c.length = ds.length) (ha : alpha.length = ds.length)
    (hbleAlpha : List.Forall₂ (· ≤ ·) alpha c)
    (hGamma : ∀ gamma,
      (moments gamma).length = ds.length ∧
        List.Forall₂ (· ≤ ·) (moments gamma) c ∧
        MixedRadix.Valid ds (moments gamma))
    (hGammaInj : Function.Injective moments)
    (hEta : ∀ beta,
      (eta beta).length = ds.length ∧
        List.Forall₂ (· ≤ ·) (digitAdd alpha (eta beta)) c ∧
        MixedRadix.Valid ds (digitAdd alpha (eta beta)))
    (hTarget : ∀ beta, moments (targetGamma beta) = digitAdd alpha (eta beta))
    (hWidthGamma : ∀ gamma,
      MixedRadix.encode ds (digitSub c (moments gamma)) < W)
    (hWidthEta : ∀ beta, MixedRadix.encode ds (eta beta) < W)
    (hWidthTarget : MixedRadix.encode ds (digitSub c alpha) < 2 * W) :
    (momentProductCoefficientCircuit R W
      (fun gamma => ⟨MixedRadix.encode ds (digitSub c (moments gamma)),
        hWidthGamma gamma⟩)
      (fun beta => ⟨MixedRadix.encode ds (eta beta), hWidthEta beta⟩)
      ⟨MixedRadix.encode ds (digitSub c alpha), hWidthTarget⟩).eval
        (Sum.elim M x) PUnit.unit =
      ∑ beta : Β, M (targetGamma beta) * x beta := by
  rw [momentProductCoefficientCircuit_eval]
  exact momentProductCircuit_reversedConvolution ds c alpha W moments eta
    targetGamma M x hc ha hbleAlpha hGamma hGammaInj hEta hTarget
    hWidthGamma hWidthEta hWidthTarget
theorem momentProductCoefficientCircuit_cost {Γ Β : Type}
    [Fintype Γ] [DecidableEq Γ] [Fintype Β] [DecidableEq Β]
    (W : ℕ) (f : Γ → Fin W) (g : Β → Fin W) (k : Fin (2 * W)) :
    (momentProductCoefficientCircuit R W f g k).cost =
      Fintype.card Γ + Fintype.card Β + (fastFullMultiplier.{u} W).cost := by
  simp [momentProductCoefficientCircuit, momentProductCircuit_cost]
theorem momentProductCoefficientCircuit_constantBits {Γ Β : Type}
    [Fintype Γ] [DecidableEq Γ] [Fintype Β] [DecidableEq Β]
    (W : ℕ) (f : Γ → Fin W) (g : Β → Fin W) (k : Fin (2 * W)) :
    (momentProductCoefficientCircuit R W f g k).constantBits =
      (fastFullMultiplier.{u} W).circuit.constantBits := by
  simp [momentProductCoefficientCircuit, momentProductCircuit_constantBits,
    Circuit.constantBits]
theorem momentProductCoefficientCircuit_multiplications {Γ Β : Type}
    [Fintype Γ] [DecidableEq Γ] [Fintype Β] [DecidableEq Β]
    (W : ℕ) (f : Γ → Fin W) (g : Β → Fin W) (k : Fin (2 * W)) :
    (momentProductCoefficientCircuit R W f g k).multiplications =
      (fastFullMultiplier.{u} W).circuit.multiplications := by
  simp [momentProductCoefficientCircuit, momentProductCircuit_multiplications]
end AlmostLinear
end
section
namespace AlmostLinear
open Polynomial DivisionFree DivisionFree.PolynomialArithmetic
universe u
variable {Γ Β Α : Type} [Fintype Γ] [DecidableEq Γ] [Fintype Β] [DecidableEq Β]
noncomputable def momentLiftCircuit (R : Type u) [CommRing R]
    (q W : ℕ) (f : Γ → Fin W) (g : Β → Fin W) (select : Α → Fin (2*W)) :
    Circuit ((Γ ⊕ Β) × Fin q) (Α × Fin q) :=
  .comp (truncatedLift.{u} q (momentProductCircuit (TruncatedRing R q) W f g))
    (.wire fun j => (select j.1, j.2))
theorem momentLiftCircuit_correct {R : Type u} [CommRing R]
    (q W : ℕ) (f : Γ → Fin W) (g : Β → Fin W) (select : Α → Fin (2*W))
    (x : (Γ ⊕ Β) × Fin q → R) (a : Α) :
    toTruncated (fun j => (momentLiftCircuit R q W f g select).eval x (a,j)) =
      (momentProductCircuit (TruncatedRing R q) W f g).eval
        (fun i => toTruncated (fun j => x (i,j))) (select a) := by
  simp only [momentLiftCircuit, Circuit.eval_comp, Circuit.eval_wire]
  exact Circuit.truncatedLift_correct q _ x (select a)
theorem momentLiftCircuit_coefficient {R : Type u} [CommRing R]
    (q W : ℕ) (f : Γ → Fin W) (g : Β → Fin W) (select : Α → Fin (2*W))
    (x : (Γ ⊕ Β) × Fin q → R) (a : Α) :
    toTruncated (fun j => (momentLiftCircuit R q W f g select).eval x (a,j)) =
      (encodedPolynomial Finset.univ
          (fun i => toTruncated (fun j => x (Sum.inl i,j))) (fun i => (f i).val) *
        encodedPolynomial Finset.univ
          (fun i => toTruncated (fun j => x (Sum.inr i,j))) (fun i => (g i).val)).coeff
        (select a).val := by
  rw [momentLiftCircuit_correct, momentProductCircuit_coeff]
theorem momentLiftCircuit_cost_le (R : Type u) [CommRing R]
    (q W : ℕ) (f : Γ → Fin W) (g : Β → Fin W) (select : Α → Fin (2*W)) :
    (momentLiftCircuit R q W f g select).cost ≤
      (q + (fastMultiplier.{u} q).cost) *
        (Fintype.card Γ + Fintype.card Β + (fastFullMultiplier.{u} W).cost) := by
  simp only [momentLiftCircuit, Circuit.comp_cost, Circuit.wire_cost, Nat.add_zero]
  simpa only [momentProductCircuit_cost] using
    truncatedLift_cost_le q (momentProductCircuit (TruncatedRing R q) W f g)
theorem momentLiftCircuit_constantBits (R : Type u) [CommRing R]
    (q W : ℕ) (f : Γ → Fin W) (g : Β → Fin W) (select : Α → Fin (2*W)) :
    (momentLiftCircuit R q W f g select).constantBits =
      (fastFullMultiplier.{u} W).circuit.constantBits +
        (fastMultiplier.{u} q).circuit.constantBits *
          (fastFullMultiplier.{u} W).circuit.multiplications := by
  simp only [momentLiftCircuit, Circuit.comp_constantBits, Circuit.constantBits,
    Nat.add_zero, truncatedLift_constantBits, momentProductCircuit_constantBits,
    momentProductCircuit_multiplications]
end AlmostLinear
end
section
namespace AlmostLinear
open Polynomial
open DivisionFree.Fourier
open scoped BigOperators
universe u v
variable {R : Type u} [CommRing R]
noncomputable def encodedMomentMatrix {Γ Β A : Type}
    [Fintype Γ] [DecidableEq Γ] (W : ℕ)
    (f : Γ → Fin W) (g : Β → Fin W) (select : A → Fin (2 * W))
    (M : Γ → R) (a : A) (b : Β) : R :=
  ∑ γ : Γ,
    if (f γ).val + (g b).val = (select a).val then M γ else 0
theorem momentProjectionCircuit_eq_encodedMomentMatrix_mul {Γ Β A : Type}
    [Fintype Γ] [DecidableEq Γ] [Fintype Β] [DecidableEq Β]
    (W : ℕ) (f : Γ → Fin W) (g : Β → Fin W)
    (select : A → Fin (2 * W)) (M : Γ → R) (x : Β → R) (a : A) :
    (momentProjectionCircuit R W f g select).eval (Sum.elim M x) a =
      ∑ b : Β, encodedMomentMatrix W f g select M a b * x b := by
  classical
  rw [momentProjectionCircuit_eval, momentProductCircuit_coeff]
  rw [coeff_encodedPolynomial_mul]
  change (∑ γ : Γ, ∑ b : Β,
      if (f γ).val + (g b).val = (select a).val then M γ * x b else 0) = _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  calc
    (∑ γ : Γ,
        if (f γ).val + (g b).val = (select a).val then M γ * x b else 0) =
      ∑ γ : Γ,
        (if (f γ).val + (g b).val = (select a).val then M γ else 0) * x b := by
          apply Finset.sum_congr rfl
          intro γ hγ
          split_ifs <;> simp
    _ = (∑ γ : Γ,
        if (f γ).val + (g b).val = (select a).val then M γ else 0) * x b := by
          rw [Finset.sum_mul]
    _ = encodedMomentMatrix W f g select M a b * x b := by
          rfl
theorem map_encodedMomentMatrix {S : Type v} [CommRing S]
    {Γ Β A : Type} [Fintype Γ] [DecidableEq Γ]
    (φ : R →+* S) (W : ℕ) (f : Γ → Fin W) (g : Β → Fin W)
    (select : A → Fin (2 * W)) (M : Γ → R) (a : A) (b : Β) :
    φ (encodedMomentMatrix W f g select M a b) =
      encodedMomentMatrix W f g select (fun γ => φ (M γ)) a b := by
  classical
  unfold encodedMomentMatrix
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro γ hγ
  split_ifs <;> simp
end AlmostLinear
end
section
namespace AlmostLinear.Hensel
open Polynomial Matrix DivisionFree DivisionFree.PolynomialArithmetic
open scoped BigOperators
universe u
variable {P Γ : Type} [Fintype P] [Fintype Γ] [DecidableEq Γ]
noncomputable def momentActionCircuit (R : Type u) [CommRing R]
    (n L q W : ℕ) (selectData : Γ × Fin L → P)
    (f : Γ → Fin W) (g : Fin n → Fin W) (select : Fin n → Fin (2*W)) :
    Circuit (P ⊕ Block n q) (Block n q) :=
  .comp (momentInputs L q selectData) (momentLiftCircuit R q W f g select)
noncomputable def momentActionMatrix {R : Type u} [CommRing R]
    (n L W : ℕ) (selectData : Γ × Fin L → P)
    (f : Γ → Fin W) (g : Fin n → Fin W) (select : Fin n → Fin (2*W)) (d : P → R) :
    Matrix (Fin n) (Fin n) R[X] :=
  encodedMomentMatrix W f g select (fixedMomentPolynomial L selectData d)
theorem momentActionCircuit_cost_le (R : Type u) [CommRing R]
    (n L q W : ℕ) (selectData : Γ × Fin L → P)
    (f : Γ → Fin W) (g : Fin n → Fin W) (select : Fin n → Fin (2*W)) :
    (momentActionCircuit R n L q W selectData f g select).cost ≤
      (q + (fastMultiplier.{u} q).cost) *
        (Fintype.card Γ + n + (fastFullMultiplier.{u} W).cost) := by
  simp only [momentActionCircuit, Circuit.comp_cost, momentInputs_cost, Nat.zero_add]
  simpa only [Fintype.card_fin] using momentLiftCircuit_cost_le R q W f g select
theorem momentActionCircuit_constantBits (R : Type u) [CommRing R]
    (n L q W : ℕ) (selectData : Γ × Fin L → P)
    (f : Γ → Fin W) (g : Fin n → Fin W) (select : Fin n → Fin (2*W)) :
    (momentActionCircuit R n L q W selectData f g select).constantBits =
      (fastFullMultiplier.{u} W).circuit.constantBits +
        (fastMultiplier.{u} q).circuit.constantBits *
          (fastFullMultiplier.{u} W).circuit.multiplications := by
  simp only [momentActionCircuit, Circuit.comp_constantBits, momentInputs_constantBits,
    Nat.zero_add, momentLiftCircuit_constantBits]
theorem momentActionCircuit_quotient {R : Type u} [CommRing R]
    (n L q W : ℕ) (selectData : Γ × Fin L → P)
    (f : Γ → Fin W) (g : Fin n → Fin W) (select : Fin n → Fin (2*W))
    (d : P → R) (x : Block n q → R) (i : Fin n) :
    toTruncated (fun j =>
      (momentActionCircuit R n L q W selectData f g select).eval (Sum.elim d x) (i,j)) =
      AdjoinRoot.mk ((X : R[X]) ^ q)
        ((momentActionMatrix n L W selectData f g select d *ᵥ polynomialBlock x) i) := by
  simp only [momentActionCircuit, Circuit.eval_comp]
  rw [momentLiftCircuit_correct]
  have hin :
      (fun k => toTruncated (fun j =>
        (momentInputs L q selectData).eval (Sum.elim d x) (k,j))) =
      Sum.elim
        (fun γ => AdjoinRoot.mk ((X : R[X]) ^ q) (fixedMomentPolynomial L selectData d γ))
        (fun β => toTruncated (fun j => x (β,j))) := by
    funext k
    cases k with
    | inl γ => exact momentInputs_quotient_left L q selectData d x γ
    | inr β => exact momentInputs_quotient_right L q selectData d x β
  rw [hin]
  rw [← momentProjectionCircuit_eval W f g select
    (Sum.elim
      (fun γ => AdjoinRoot.mk ((X : R[X]) ^ q) (fixedMomentPolynomial L selectData d γ))
      (fun β => toTruncated (fun j => x (β,j)))) i]
  rw [momentProjectionCircuit_eq_encodedMomentMatrix_mul]
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, momentActionMatrix,
    map_encodedMomentMatrix]
  rfl
theorem momentActionCircuit_correct {R : Type u} [CommRing R]
    (n L q W : ℕ) (selectData : Γ × Fin L → P)
    (f : Γ → Fin W) (g : Fin n → Fin W) (select : Fin n → Fin (2*W))
    (d : P → R) (x : Block n q → R) (i : Fin n) (j : Fin q) :
    (momentActionCircuit R n L q W selectData f g select).eval (Sum.elim d x) (i,j) =
      ((momentActionMatrix n L W selectData f g select d *ᵥ polynomialBlock x) i).coeff j.val := by
  have hquot := momentActionCircuit_quotient n L q W selectData f g select d x i
  have hdiv := (AdjoinRoot.mk_eq_mk).mp hquot
  have hc := X_pow_dvd_iff.mp hdiv j.val j.isLt
  rw [Polynomial.coeff_sub, vectorPolynomial_coeff_of_lt q j.val _ j.isLt] at hc
  exact sub_eq_zero.mp hc
end AlmostLinear.Hensel
end
section
namespace AlmostLinear
variable {ι : Type*}
def blockLocal (width γ : ι → ℕ) (i : ι) : ℕ := γ i % width i
def blockNumber (width γ : ι → ℕ) (i : ι) : ℕ := γ i / width i
def blockOffset (width γ : ι → ℕ) (i : ι) : ℕ := width i * blockNumber width γ i
theorem block_decomposition (width γ : ι → ℕ) :
    blockLocal width γ + blockOffset width γ = γ := by
  funext i
  exact Nat.mod_add_div (γ i) (width i)
theorem blockLocal_lt (width γ : ι → ℕ) (hwidth : ∀ i, 0 < width i) (i : ι) :
    blockLocal width γ i < width i := Nat.mod_lt _ (hwidth i)
theorem blockNumber_lt (width blocks γ : ι → ℕ) (hwidth : ∀ i, 0 < width i)
    (hγ : ∀ i, γ i < blocks i * width i) (i : ι) :
    blockNumber width γ i < blocks i :=
  (Nat.div_lt_iff_lt_mul (hwidth i)).mpr (hγ i)
theorem block_decomposition_unique (width γ α ε : ι → ℕ)
    (hα : ∀ i, α i < width i) (hγ : ∀ i, γ i = α i + width i * ε i) :
    α = blockLocal width γ ∧ ε = blockNumber width γ := by
  constructor
  · funext i
    simp [blockLocal, hγ, Nat.mod_eq_of_lt (hα i)]
  · funext i
    have hpos : 0 < width i := lt_of_le_of_lt (Nat.zero_le _) (hα i)
    simp [blockNumber, hγ, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (hα i)]
end AlmostLinear
end
section
namespace AlmostLinear
open Polynomial Matrix Module
open scoped BigOperators
variable {R B ι κ δ : Type*} [CommRing R] [CommRing B] [Algebra R B]
  [Fintype ι] [Fintype δ]
def powerProduct (targets : δ → B) (α : δ → ℕ) : B := ∏ i, targets i ^ α i
theorem powerProduct_add (targets : δ → B) (α β : δ → ℕ) :
    powerProduct targets (α + β) = powerProduct targets α * powerProduct targets β := by
  simp [powerProduct, pow_add, Finset.prod_mul_distrib]
noncomputable def pairingMatrix (basis : Basis ι R B) (ell : B →ₗ[R] R) : Matrix ι ι R :=
  fun i j => ell (basis i * basis j)
theorem pairing_in_coordinates (basis : Basis ι R B) (ell : B →ₗ[R] R) (u v : B) :
    ell (u * v) = ∑ i, ∑ j,
      basis.repr u i * basis.repr v j * ell (basis i * basis j) := by
  conv_lhs => rw [← basis.sum_repr u, ← basis.sum_repr v]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
noncomputable def productEvaluationMatrix (basis : Basis ι R B) (targets : δ → B)
    (index : κ → δ → ℕ) : Matrix ι κ R :=
  fun i a => basis.repr (powerProduct targets (index a)) i
def moment (ell : B →ₗ[R] R) (targets : δ → B) (γ : δ → ℕ) : R :=
  ell (powerProduct targets γ)
theorem moment_block_eq_transpose (basis : Basis ι R B) (ell : B →ₗ[R] R)
    (targets : δ → B) (index : κ → δ → ℕ) (β : δ → ℕ) (a : κ) :
    moment ell targets (index a + β) =
      ((productEvaluationMatrix basis targets index)ᵀ *ᵥ
        (pairingMatrix basis ell *ᵥ fun j => basis.repr (powerProduct targets β) j)) a := by
  rw [moment, powerProduct_add, pairing_in_coordinates basis ell]
  simp only [Matrix.mulVec, dotProduct, transpose_apply, productEvaluationMatrix,
    pairingMatrix, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem gram_eq_moments (basis : Basis ι R B) (ell : B →ₗ[R] R)
    (targets : δ → B) (index : κ → δ → ℕ) (a b : κ) :
    ((productEvaluationMatrix basis targets index)ᵀ * pairingMatrix basis ell *
      productEvaluationMatrix basis targets index) a b =
        moment ell targets (index a + index b) := by
  have h := moment_block_eq_transpose basis ell targets index (index b) a
  rw [Matrix.mulVec_mulVec] at h
  exact h.symm
noncomputable def topCoefficient (F : R[X]) (hf : F.Monic) : AdjoinRoot F →ₗ[R] R :=
  (Polynomial.lcoeff R (F.natDegree - 1)).comp (AdjoinRoot.modByMonicHom hf)
theorem quotient_pairing_eq_hankel (F : R[X]) (hf : F.Monic) :
    pairingMatrix (AdjoinRoot.powerBasis' hf).basis (topCoefficient F hf) =
      hankel F F.natDegree := by
  ext i j
  change (AdjoinRoot.modByMonicHom hf
    ((AdjoinRoot.powerBasis' hf).basis i * (AdjoinRoot.powerBasis' hf).basis j)).coeff
      (F.natDegree - 1) = _
  rw [(AdjoinRoot.powerBasis' hf).basis_eq_pow, (AdjoinRoot.powerBasis' hf).basis_eq_pow]
  change (AdjoinRoot.modByMonicHom hf
    (AdjoinRoot.root F ^ i.val * AdjoinRoot.root F ^ j.val)).coeff _ = _
  rw [← pow_add, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.modByMonicHom_mk]
  rfl
end AlmostLinear
end
section
namespace AlmostLinear.Hensel
open DivisionFree DivisionFree.PolynomialArithmetic
universe u
variable {P Γ : Type} [Fintype P] [Fintype Γ] [DecidableEq Γ]
def momentActionCostFactor (L : ℕ) : ℕ :=
  1 + 893 * (Nat.log 2 (2 * L) + 1) *
    (Nat.log 2 (Nat.log 2 (2 * L) + 1) + 2)
theorem precisionMultiplier_cost_le (q L : ℕ) (hq : q ≤ L) :
    q + (fastMultiplier.{u} q).cost ≤ q * momentActionCostFactor L := by
  have hlog₁ : Nat.log 2 (2 * q) ≤ Nat.log 2 (2 * L) :=
    Nat.log_mono_right (Nat.mul_le_mul_left 2 hq)
  have harg : Nat.log 2 (2 * q) + 1 ≤ Nat.log 2 (2 * L) + 1 := by omega
  have hlog₂ : Nat.log 2 (Nat.log 2 (2 * q) + 1) ≤
      Nat.log 2 (Nat.log 2 (2 * L) + 1) := Nat.log_mono_right harg
  have hbound := fastMultiplier_cantor_cost_le.{u} q
  unfold momentActionCostFactor
  calc
    q + (fastMultiplier.{u} q).cost ≤
        q + 893 * q * (Nat.log 2 (2 * q) + 1) *
          (Nat.log 2 (Nat.log 2 (2 * q) + 1) + 2) := Nat.add_le_add_left hbound q
    _ ≤ q * (1 + 893 * (Nat.log 2 (2 * L) + 1) *
          (Nat.log 2 (Nat.log 2 (2 * L) + 1) + 2)) := by
      have hfac :
          893 * (Nat.log 2 (2 * q) + 1) *
              (Nat.log 2 (Nat.log 2 (2 * q) + 1) + 2) ≤
            893 * (Nat.log 2 (2 * L) + 1) *
              (Nat.log 2 (Nat.log 2 (2 * L) + 1) + 2) := by
        gcongr
      calc
        _ = q * (1 + 893 * (Nat.log 2 (2 * q) + 1) *
              (Nat.log 2 (Nat.log 2 (2 * q) + 1) + 2)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left q (Nat.add_le_add_left hfac 1)
theorem momentActionCircuit_cost_scaled (R : Type u) [CommRing R]
    (n L q W : ℕ) (hq : q ≤ L) (selectData : Γ × Fin L → P)
    (f : Γ → Fin W) (g : Fin n → Fin W) (select : Fin n → Fin (2 * W)) :
    (momentActionCircuit R n L q W selectData f g select).cost ≤
      (momentActionCostFactor L *
        (Fintype.card Γ + n + (fastFullMultiplier.{u} W).cost)) * q := by
  have hcost := momentActionCircuit_cost_le R n L q W selectData f g select
  have hscale := precisionMultiplier_cost_le.{u} q L hq
  calc
    (momentActionCircuit R n L q W selectData f g select).cost ≤
        (q + (fastMultiplier.{u} q).cost) *
          (Fintype.card Γ + n + (fastFullMultiplier.{u} W).cost) := hcost
    _ ≤ (q * momentActionCostFactor L) *
          (Fintype.card Γ + n + (fastFullMultiplier.{u} W).cost) :=
            Nat.mul_le_mul_right _ hscale
    _ = _ := by ring
noncomputable def momentActionBitsSlope (L W : ℕ) : ℕ :=
  (fastFullMultiplier.{u} W).circuit.constantBits +
    30 * (Nat.log 2 (2 * L) + 1) *
      (fastFullMultiplier.{u} W).circuit.multiplications
theorem momentActionCircuit_constantBits_scaled (R : Type u) [CommRing R]
    (n L q W : ℕ) (hq : q ≤ L) (hqpos : 0 < q)
    (selectData : Γ × Fin L → P) (f : Γ → Fin W) (g : Fin n → Fin W)
    (select : Fin n → Fin (2 * W)) :
    (momentActionCircuit R n L q W selectData f g select).constantBits ≤
      momentActionBitsSlope.{u} L W * q := by
  have hlog : Nat.log 2 (2 * q) ≤ Nat.log 2 (2 * L) :=
    Nat.log_mono_right (Nat.mul_le_mul_left 2 hq)
  have hmultBits := fastMultiplier_constantBits_le.{u} q
  rw [momentActionCircuit_constantBits]
  have hbase : (fastFullMultiplier.{u} W).circuit.constantBits ≤
      q * (fastFullMultiplier.{u} W).circuit.constantBits := by
    calc
      _ = (fastFullMultiplier.{u} W).circuit.constantBits * 1 := by simp
      _ ≤ (fastFullMultiplier.{u} W).circuit.constantBits * q :=
        Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hmulBits : (fastMultiplier.{u} q).circuit.constantBits ≤
      30 * q * (Nat.log 2 (2 * L) + 1) := by
    calc
      _ ≤ 30 * q * (Nat.log 2 (2 * q) + 1) := hmultBits
      _ ≤ _ := Nat.mul_le_mul_left (30 * q) (Nat.add_le_add_right hlog 1)
  calc
    _ ≤ q * (fastFullMultiplier.{u} W).circuit.constantBits +
          (30 * q * (Nat.log 2 (2 * L) + 1)) *
            (fastFullMultiplier.{u} W).circuit.multiplications := by
          exact Nat.add_le_add hbase
            (Nat.mul_le_mul_right _ hmulBits)
    _ = q * ((fastFullMultiplier.{u} W).circuit.constantBits +
          30 * (Nat.log 2 (2 * L) + 1) *
            (fastFullMultiplier.{u} W).circuit.multiplications) := by ring_nf
    _ = momentActionBitsSlope.{u} L W * q := by
          unfold momentActionBitsSlope
          exact Nat.mul_comm q ((fastFullMultiplier.{u} W).circuit.constantBits +
            30 * (Nat.log 2 (2 * L) + 1) *
              (fastFullMultiplier.{u} W).circuit.multiplications)
theorem momentActionSolve_cost_le (R : Type u) [CommRing R]
    (n L W : ℕ) (selectData : Γ × Fin L → P)
    (f : Γ → Fin W) (g : Fin n → Fin W) (select : Fin n → Fin (2 * W))
    (base : Circuit (P ⊕ Block n 1) (Block n 1)) :
    (solve n base (momentActionCircuit R n L · W selectData f g select) L).cost ≤
      L * (base.cost +
        (momentActionCostFactor L *
            (Fintype.card Γ + n + (fastFullMultiplier.{u} W).cost) + 2 * n) *
          Nat.clog 2 L) := by
  let K := momentActionCostFactor L *
    (Fintype.card Γ + n + (fastFullMultiplier.{u} W).cost)
  have haction : ∀ j ≤ L,
      (momentActionCircuit R n L j W selectData f g select).cost ≤ K * j := by
    intro j hj
    simpa [K] using momentActionCircuit_cost_scaled R n L j W hj selectData f g select
  simpa [K] using solve_cost_le n L K base
    (momentActionCircuit R n L · W selectData f g select) haction
theorem momentActionSolve_constantBits_le (R : Type u) [CommRing R]
    (n L W : ℕ) (selectData : Γ × Fin L → P)
    (f : Γ → Fin W) (g : Fin n → Fin W) (select : Fin n → Fin (2 * W))
    (base : Circuit (P ⊕ Block n 1) (Block n 1)) :
    (solve n base (momentActionCircuit R n L · W selectData f g select) L).constantBits ≤
    L * (base.constantBits + momentActionBitsSlope.{u} L W * Nat.clog 2 L) := by
  let K := momentActionBitsSlope.{u} L W
  have haction : ∀ j, 0 < j → j ≤ L →
      (momentActionCircuit R n L j W selectData f g select).constantBits ≤ K * j := by
    intro j hj hle
    simpa [K] using momentActionCircuit_constantBits_scaled R n L j W hle hj
      selectData f g select
  simpa [K] using solve_constantBits_le_positive n L K base
    (momentActionCircuit R n L · W selectData f g select) haction
end AlmostLinear.Hensel
end
section
namespace AlmostLinear.Hensel
open Polynomial Matrix DivisionFree DivisionFree.PolynomialArithmetic
open scoped BigOperators
universe u
variable {R : Type u} [CommRing R] {P Γ : Type} [Fintype P] [Fintype Γ]
  [DecidableEq Γ] {n q : ℕ}
theorem polynomialBlock_add (x y : Block n q → R) :
    polynomialBlock (x + y) = polynomialBlock x + polynomialBlock y := by
  funext i
  apply Polynomial.ext
  intro k
  by_cases hk : k < q
  · simp [polynomialBlock, vectorPolynomial_coeff_of_lt, hk]
  · have hk' : q ≤ k := Nat.le_of_not_gt hk
    simp [polynomialBlock, vectorPolynomial_coeff_eq_zero_of_ge, hk']
theorem polynomialBlock_smul (c : R) (x : Block n q → R) :
    polynomialBlock (c • x) = c • polynomialBlock x := by
  funext i
  apply Polynomial.ext
  intro k
  by_cases hk : k < q
  · simp [polynomialBlock, vectorPolynomial_coeff_of_lt, hk]
  · have hk' : q ≤ k := Nat.le_of_not_gt hk
    simp [polynomialBlock, vectorPolynomial_coeff_eq_zero_of_ge, hk']
theorem momentActionCircuit_add (n L q W : ℕ)
    (selectData : Γ × Fin L → P) (f : Γ → Fin W) (g : Fin n → Fin W)
    (select : Fin n → Fin (2 * W)) (d : P → R)
    (x y : Block n q → R) :
    (momentActionCircuit R n L q W selectData f g select).eval
        (Sum.elim d (x + y)) =
      (momentActionCircuit R n L q W selectData f g select).eval (Sum.elim d x) +
        (momentActionCircuit R n L q W selectData f g select).eval (Sum.elim d y) := by
  funext ij
  rcases ij with ⟨i, j⟩
  have hsum := momentActionCircuit_correct n L q W selectData f g select d (x + y) i j
  have hx := momentActionCircuit_correct n L q W selectData f g select d x i j
  have hy := momentActionCircuit_correct n L q W selectData f g select d y i j
  calc
    (momentActionCircuit R n L q W selectData f g select).eval
        (Sum.elim d (x + y)) (i, j) =
        ((momentActionMatrix n L W selectData f g select d *ᵥ
          polynomialBlock (x + y)) i).coeff j.val := hsum
    _ = ((momentActionMatrix n L W selectData f g select d *ᵥ polynomialBlock x) i).coeff j.val +
        ((momentActionMatrix n L W selectData f g select d *ᵥ polynomialBlock y) i).coeff j.val := by
          simp only [polynomialBlock_add, Matrix.mulVec_add, Pi.add_apply,
            Polynomial.coeff_add]
    _ = (momentActionCircuit R n L q W selectData f g select).eval (Sum.elim d x) (i,j) +
        (momentActionCircuit R n L q W selectData f g select).eval (Sum.elim d y) (i,j) := by
          rw [← hx, ← hy]
theorem momentActionCircuit_smul (n L q W : ℕ)
    (selectData : Γ × Fin L → P) (f : Γ → Fin W) (g : Fin n → Fin W)
    (select : Fin n → Fin (2 * W)) (d : P → R)
    (c : R) (x : Block n q → R) :
    (momentActionCircuit R n L q W selectData f g select).eval
        (Sum.elim d (c • x)) =
      c • (momentActionCircuit R n L q W selectData f g select).eval (Sum.elim d x) := by
  funext ij
  rcases ij with ⟨i, j⟩
  have hcx := momentActionCircuit_correct n L q W selectData f g select d (c • x) i j
  have hx := momentActionCircuit_correct n L q W selectData f g select d x i j
  calc
    (momentActionCircuit R n L q W selectData f g select).eval
        (Sum.elim d (c • x)) (i,j) =
        ((momentActionMatrix n L W selectData f g select d *ᵥ
          polynomialBlock (c • x)) i).coeff j.val := hcx
    _ = c * ((momentActionMatrix n L W selectData f g select d *ᵥ
        polynomialBlock x) i).coeff j.val := by
          simp only [polynomialBlock_smul, Matrix.mulVec_smul, Pi.smul_apply,
            smul_eq_mul, Polynomial.coeff_smul]
    _ = c • (momentActionCircuit R n L q W selectData f g select).eval
        (Sum.elim d x) (i,j) := by rw [← hx]; rfl
omit [Fintype P] in
theorem henselBase_eval (n : ℕ) (selectModulus : Fin n → P)
    (d : P → R) (b : Block n 1 → R) (i : Fin n) :
    (henselBase.{u} n selectModulus).eval (Sum.elim d b)
        (i, ⟨0, by omega⟩) =
      ∑ j : Fin n, (monicPolynomial n (d ∘ selectModulus)).coeff (i.val + j.val + 1) *
        b (j, ⟨0, by omega⟩) := by
  let a : Fin n → R := d ∘ selectModulus
  let rhs : Fin n → R := fun j => b (j, ⟨0, by omega⟩)
  have hinput : (fun j : Bool × Fin n =>
      Sum.elim d b (if j.1 then Sum.inr (j.2, (⟨0, by omega⟩ : Fin 1))
        else Sum.inl (selectModulus j.2))) =
      (fun j => if j.1 then rhs j.2 else a j.2) := by
    funext j
    rcases j with ⟨bj, j⟩
    cases bj <;> simp [rhs, a]
  have hout : (henselBase.{u} n selectModulus).eval (Sum.elim d b)
      (i, ⟨0, by omega⟩) =
      (hankelSolveCircuit.{u} n).eval (fun j => if j.1 then rhs j.2 else a j.2) i := by
    simp only [henselBase, Circuit.eval_comp_function, Circuit.eval_wire_function]
    rw [hinput]
  simpa [rhs, a] using hout.trans (hankelSolveCircuit_eval n a rhs i)
omit [Fintype P] in
theorem henselBase_add (n : ℕ) (selectModulus : Fin n → P)
    (d : P → R) (b₁ b₂ : Block n 1 → R) :
    (henselBase.{u} n selectModulus).eval (Sum.elim d (b₁ + b₂)) =
      (henselBase.{u} n selectModulus).eval (Sum.elim d b₁) +
        (henselBase.{u} n selectModulus).eval (Sum.elim d b₂) := by
  funext ij
  rcases ij with ⟨i, j⟩
  have hj : j = (⟨0, by omega⟩ : Fin 1) := Fin.eq_zero j
  subst j
  simp only [henselBase_eval, Pi.add_apply, mul_add]
  rw [← Finset.sum_add_distrib]
omit [Fintype P] in
theorem henselBase_smul (n : ℕ) (selectModulus : Fin n → P)
    (d : P → R) (c : R) (b : Block n 1 → R) :
    (henselBase.{u} n selectModulus).eval (Sum.elim d (c • b)) =
      c • (henselBase.{u} n selectModulus).eval (Sum.elim d b) := by
  funext ij
  rcases ij with ⟨i, j⟩
  have hj : j = (⟨0, by omega⟩ : Fin 1) := Fin.eq_zero j
  subst j
  simp only [henselBase_eval, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring
theorem solve_moment_add (n L W : ℕ) (selectData : Γ × Fin L → P)
    (f : Γ → Fin W) (g : Fin n → Fin W) (select : Fin n → Fin (2 * W))
    (selectModulus : Fin n → P) (d : P → R) (q : ℕ)
    (b₁ b₂ : Block n q → R) :
    (solve n (henselBase.{u} n selectModulus)
      (fun q => momentActionCircuit R n L q W selectData f g select) q).eval
        (Sum.elim d (b₁ + b₂)) =
      (solve n (henselBase.{u} n selectModulus)
        (fun q => momentActionCircuit R n L q W selectData f g select) q).eval
          (Sum.elim d b₁) +
      (solve n (henselBase.{u} n selectModulus)
        (fun q => momentActionCircuit R n L q W selectData f g select) q).eval
          (Sum.elim d b₂) := by
  apply solve_add_of_components
    (hbase := henselBase_add n selectModulus d)
    (haction := fun q => momentActionCircuit_add n L q W selectData f g select d)
theorem solve_moment_smul (n L W : ℕ) (selectData : Γ × Fin L → P)
    (f : Γ → Fin W) (g : Fin n → Fin W) (select : Fin n → Fin (2 * W))
    (selectModulus : Fin n → P) (d : P → R) (q : ℕ)
    (c : R) (b : Block n q → R) :
    (solve n (henselBase.{u} n selectModulus)
      (fun q => momentActionCircuit R n L q W selectData f g select) q).eval
        (Sum.elim d (c • b)) =
      c • (solve n (henselBase.{u} n selectModulus)
        (fun q => momentActionCircuit R n L q W selectData f g select) q).eval
          (Sum.elim d b) := by
  apply solve_smul_of_components
    (hbase := henselBase_smul n selectModulus d)
    (haction := fun q => momentActionCircuit_smul n L q W selectData f g select d)
end AlmostLinear.Hensel
end
section
namespace AlmostLinear
open Polynomial
variable {R : Type*} [CommRing R]
def paddingSize (n : ℕ) : ℕ := 2 ^ Nat.clog 2 n
theorem le_paddingSize (n : ℕ) : n ≤ paddingSize n := by
  exact Nat.le_pow_clog (by decide) n
theorem paddingSize_pos (n : ℕ) : 0 < paddingSize n := by
  unfold paddingSize
  exact Nat.pow_pos (by decide)
theorem paddingSize_le_two_mul (n : ℕ) (hn : 0 < n) : paddingSize n ≤ 2 * n := by
  unfold paddingSize
  by_cases h : n = 1
  · subst n
    simp
  · have hn' : 1 < n := by omega
    have hk : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) hn'
    have hpred : 2 ^ (Nat.clog 2 n).pred < n :=
      Nat.pow_pred_clog_lt_self (by decide) hn'
    have hpow : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n).pred := by
      calc
        2 ^ Nat.clog 2 n = 2 ^ (Nat.clog 2 n).pred.succ := by
          congr 1
          exact (Nat.succ_pred_eq_of_pos hk).symm
        _ = 2 ^ (Nat.clog 2 n).pred * 2 := by rw [Nat.pow_succ]
        _ = 2 * 2 ^ (Nat.clog 2 n).pred := Nat.mul_comm _ _
    rw [hpow]
    omega
theorem paddedPowerOfTwo_monic (f : R[X]) (hf : f.Monic) (n : ℕ) :
    ((X : R[X]) ^ (paddingSize n - n) * f).Monic := by
  exact padded_monic f hf (paddingSize n - n)
theorem natDegree_paddedPowerOfTwo (f : R[X]) (hf : f.Monic) (n : ℕ)
    [Nontrivial R] (hdeg : f.natDegree = n) :
    ((X : R[X]) ^ (paddingSize n - n) * f).natDegree = paddingSize n := by
  have hp : ((X : R[X]) ^ (paddingSize n - n)).Monic := monic_X_pow _
  have hlead :
      leadingCoeff ((X : R[X]) ^ (paddingSize n - n)) * leadingCoeff f ≠ 0 := by
    rw [hp.leadingCoeff, hf.leadingCoeff]
    simp
  rw [natDegree_mul' hlead, natDegree_X_pow, hdeg]
  exact Nat.sub_add_cancel (le_paddingSize n)
theorem paddedPowerOfTwo_modularComposition (f a g : R[X]) (hf : f.Monic) (n : ℕ) :
    modularComposition ((X : R[X]) ^ (paddingSize n - n) * f) a g %ₘ f =
      modularComposition f a g := by
  exact padded_modularComposition f a g hf (paddingSize n - n)
end AlmostLinear
end
section
namespace AlmostLinear
open Polynomial
open DivisionFree DivisionFree.PolynomialArithmetic
universe u
variable {R : Type u} [CommRing R]
theorem coefficientVector_polynomial (n : ℕ) (p : R[X])
    (hp : p.degree < (n : WithBot ℕ)) :
    vectorPolynomial n (fun i => p.coeff i.val) = p := by
  apply vectorPolynomial_coefficients
  intro k hk
  apply Polynomial.coeff_eq_zero_of_degree_lt
  exact hp.trans_le (by exact_mod_cast hk)
theorem monicRemainder_circuit (F H : R[X]) (hF : F.Monic)
    (hH : H.degree < ((2 * F.natDegree : ℕ) : WithBot ℕ)) :
    vectorPolynomial F.natDegree
      ((fastMonicReduction.{u} F.natDegree).circuit.eval
        (Sum.elim (fun i => F.coeff i.val) (fun i => H.coeff i.val))) = H %ₘ F := by
  rw [(fastMonicReduction.{u} F.natDegree).correct R,
    monicPolynomial_coefficients F hF, coefficientVector_polynomial _ H hH]
theorem quotientProduct_circuit (F A B : R[X]) (hF : F.Monic)
    (hA : A.degree < (F.natDegree : WithBot ℕ))
    (hB : B.degree < (F.natDegree : WithBot ℕ)) :
    vectorPolynomial F.natDegree
      ((quotientProductCircuit.{u} F.natDegree).eval
        (Sum.elim (fun i => F.coeff i.val)
          (fun j => if j.1 then B.coeff j.2.val else A.coeff j.2.val))) =
      (A * B) %ₘ F := by
  rw [quotientProductCircuit_correct, monicPolynomial_coefficients F hF]
  simp only [Bool.false_eq_true, if_false, if_true]
  rw [coefficientVector_polynomial _ A hA, coefficientVector_polynomial _ B hB]
theorem quotientProduct_circuit_mk (F A B : R[X]) (hF : F.Monic)
    (hA : A.degree < (F.natDegree : WithBot ℕ))
    (hB : B.degree < (F.natDegree : WithBot ℕ)) :
    AdjoinRoot.mk F
      (vectorPolynomial F.natDegree
        ((quotientProductCircuit.{u} F.natDegree).eval
          (Sum.elim (fun i => F.coeff i.val)
            (fun j => if j.1 then B.coeff j.2.val else A.coeff j.2.val)))) =
      AdjoinRoot.mk F A * AdjoinRoot.mk F B := by
  rw [quotientProduct_circuit F A B hF hA hB, mk_modByMonic, map_mul]
end AlmostLinear
end
section
namespace AlmostLinear
open Polynomial DivisionFree DivisionFree.PolynomialArithmetic
universe u
abbrev CompositionInput (n : ℕ) := Fin n ⊕ (Fin n ⊕ Fin n)
def paddedModulusCircuit (n N : ℕ) : Circuit (Fin n) (Fin N) :=
  Circuit.partialWire fun i =>
    if hi : N - n ≤ i.val ∧ i.val - (N - n) < n then
      some ⟨i.val - (N - n), hi.2⟩ else none
theorem paddedModulusCircuit_polynomial {R : Type u} [CommRing R]
    (n N : ℕ) (hnN : n ≤ N) (a : Fin n → R) :
    vectorPolynomial N ((paddedModulusCircuit n N).eval a) =
      X ^ (N - n) * vectorPolynomial n a := by
  classical
  ext k
  rw [Polynomial.coeff_X_pow_mul']
  by_cases hk : k < N
  · rw [vectorPolynomial_coeff_of_lt N k _ hk]
    by_cases hshift : N - n ≤ k
    · have hi : k - (N - n) < n := by omega
      simp [paddedModulusCircuit, hshift, hi, show N ≤ k + n by omega,
        vectorPolynomial_coeff_of_lt]
    · simp [paddedModulusCircuit, hshift, show ¬N ≤ k + n by omega]
  · rw [vectorPolynomial_coeff_eq_zero_of_ge N k _ (Nat.le_of_not_gt hk)]
    have hshift : N - n ≤ k := by omega
    have hi : n ≤ k - (N - n) := by omega
    simp [hshift, vectorPolynomial_coeff_eq_zero_of_ge n _ a hi]
theorem paddedModulusCircuit_monicPolynomial {R : Type u} [CommRing R]
    (n N : ℕ) (hnN : n ≤ N) (a : Fin n → R) :
    monicPolynomial N ((paddedModulusCircuit n N).eval a) =
      X ^ (N - n) * monicPolynomial n a := by
  rw [monicPolynomial, paddedModulusCircuit_polynomial n N hnN,
    monicPolynomial, mul_add, ← pow_add, Nat.sub_add_cancel hnN]
def paddedCompositionInput (n N : ℕ) : Circuit (CompositionInput n) (CompositionInput N) :=
  .pair (.comp (.wire Sum.inl) (paddedModulusCircuit n N))
    (.pair (.comp (.wire (fun i => Sum.inr (Sum.inl i))) (resize n N))
      (.comp (.wire (fun i => Sum.inr (Sum.inr i))) (resize n N)))
theorem paddedCompositionInput_eval {R : Type u} [Ring R]
    (n N : ℕ) (a b g : Fin n → R) :
    (paddedCompositionInput n N).eval (Sum.elim a (Sum.elim b g)) =
      Sum.elim ((paddedModulusCircuit n N).eval a)
        (Sum.elim ((resize n N).eval b) ((resize n N).eval g)) := by
  simp [paddedCompositionInput, Circuit.eval_pair_function, Circuit.eval_comp_function,
    Circuit.eval_wire_function]
theorem paddedCompositionInput_cost (n N : ℕ) : (paddedCompositionInput n N).cost = 0 := by
  simp [paddedCompositionInput, paddedModulusCircuit, resize_cost]
theorem paddedCompositionInput_constantBits (n N : ℕ) :
    (paddedCompositionInput n N).constantBits = 0 := by
  simp [paddedCompositionInput, paddedModulusCircuit, Circuit.constantBits, resize_constantBits]
noncomputable def paddedCompositionCircuit (n N : ℕ)
    (C : Circuit (CompositionInput N) (Fin N)) :
    Circuit (CompositionInput n) (Fin n) :=
  .comp
    (.pair (.wire Sum.inl)
      (.comp (.comp (paddedCompositionInput n N) C) (resize N (2 * n))))
    (monicReductionCircuit.{u} n)
theorem paddedCompositionCircuit_cost (n N : ℕ)
    (C : Circuit (CompositionInput N) (Fin N)) :
    (paddedCompositionCircuit.{u} n N C).cost = C.cost + (monicReductionCircuit.{u} n).cost := by
  simp [paddedCompositionCircuit, paddedCompositionInput_cost, resize_cost]
theorem paddedCompositionCircuit_constantBits (n N : ℕ)
    (C : Circuit (CompositionInput N) (Fin N)) :
    (paddedCompositionCircuit.{u} n N C).constantBits =
      C.constantBits + (monicReductionCircuit.{u} n).constantBits := by
  simp [paddedCompositionCircuit, paddedCompositionInput_constantBits,
    Circuit.constantBits, resize_constantBits]
theorem paddedCompositionCircuit_correct {R : Type u} [CommRing R]
    (n N : ℕ) (hnN : n ≤ N) (hN : N ≤ 2 * n)
    (C : Circuit (CompositionInput N) (Fin N))
    (hC : ∀ a b g : Fin N → R,
      vectorPolynomial N (C.eval (Sum.elim a (Sum.elim b g))) =
        modularComposition (monicPolynomial N a) (vectorPolynomial N b) (vectorPolynomial N g))
    (a b g : Fin n → R) :
    vectorPolynomial n ((paddedCompositionCircuit.{u} n N C).eval
      (Sum.elim a (Sum.elim b g))) =
      modularComposition (monicPolynomial n a) (vectorPolynomial n b) (vectorPolynomial n g) := by
  simp only [paddedCompositionCircuit, Circuit.eval_comp_function, Circuit.eval_pair_function,
    Circuit.eval_wire_function, Sum.elim_inl, paddedCompositionInput_eval]
  rw [monicReductionCircuit_correct, vectorPolynomial_resize_eq_of_le hN, hC,
    paddedModulusCircuit_monicPolynomial n N hnN,
    vectorPolynomial_resize_eq_of_le hnN, vectorPolynomial_resize_eq_of_le hnN]
  exact padded_modularComposition _ _ _ (monicPolynomial_monic n a) (N - n)
noncomputable def powerOfTwoCompositionCircuit (n : ℕ)
    (C : Circuit (CompositionInput (paddingSize n)) (Fin (paddingSize n))) :
    Circuit (CompositionInput n) (Fin n) :=
  if n = 0 then .zero else paddedCompositionCircuit.{u} n (paddingSize n) C
theorem powerOfTwoCompositionCircuit_correct {R : Type u} [CommRing R]
    (n : ℕ) (C : Circuit (CompositionInput (paddingSize n)) (Fin (paddingSize n)))
    (hC : ∀ a b g : Fin (paddingSize n) → R,
      vectorPolynomial (paddingSize n) (C.eval (Sum.elim a (Sum.elim b g))) =
        modularComposition (monicPolynomial (paddingSize n) a)
          (vectorPolynomial (paddingSize n) b) (vectorPolynomial (paddingSize n) g))
    (a b g : Fin n → R) :
    vectorPolynomial n ((powerOfTwoCompositionCircuit.{u} n C).eval
      (Sum.elim a (Sum.elim b g))) =
      modularComposition (monicPolynomial n a) (vectorPolynomial n b) (vectorPolynomial n g) := by
  classical
  by_cases hn : n = 0
  · subst n
    simp [powerOfTwoCompositionCircuit, vectorPolynomial, monicPolynomial, modularComposition]
  · rw [powerOfTwoCompositionCircuit, if_neg hn]
    exact paddedCompositionCircuit_correct n (paddingSize n) (le_paddingSize n)
      (paddingSize_le_two_mul n (Nat.pos_of_ne_zero hn)) C hC a b g
theorem powerOfTwoCompositionCircuit_cost_le (n : ℕ)
    (C : Circuit (CompositionInput (paddingSize n)) (Fin (paddingSize n))) :
    (powerOfTwoCompositionCircuit.{u} n C).cost ≤
      C.cost + (fastSeriesInverse.{u} n).cost + 2 * (fastMultiplier.{u} n).cost + 2 * n := by
  by_cases hn : n = 0
  · rw [powerOfTwoCompositionCircuit, if_pos hn]
    exact Nat.zero_le _
  · rw [powerOfTwoCompositionCircuit, if_neg hn, paddedCompositionCircuit_cost,
      monicReductionCircuit_cost]
    omega
theorem powerOfTwoCompositionCircuit_polynomial_correct {R : Type u} [CommRing R]
    (F inner outer : R[X]) (hF : F.Monic)
    (hinner : inner.degree < (F.natDegree : WithBot ℕ))
    (houter : outer.degree < (F.natDegree : WithBot ℕ))
    (C : Circuit (CompositionInput (paddingSize F.natDegree)) (Fin (paddingSize F.natDegree)))
    (hC : ∀ a b g : Fin (paddingSize F.natDegree) → R,
      vectorPolynomial (paddingSize F.natDegree) (C.eval (Sum.elim a (Sum.elim b g))) =
        modularComposition (monicPolynomial (paddingSize F.natDegree) a)
          (vectorPolynomial (paddingSize F.natDegree) b)
          (vectorPolynomial (paddingSize F.natDegree) g)) :
    vectorPolynomial F.natDegree ((powerOfTwoCompositionCircuit.{u} F.natDegree C).eval
      (Sum.elim (fun i => F.coeff i.val)
        (Sum.elim (fun i => inner.coeff i.val) (fun i => outer.coeff i.val)))) =
      modularComposition F inner outer := by
  rw [powerOfTwoCompositionCircuit_correct _ C hC, monicPolynomial_coefficients F hF,
    coefficientVector_polynomial _ inner hinner, coefficientVector_polynomial _ outer houter]
theorem powerOfTwoCompositionCircuit_constantBits_le (n : ℕ)
    (C : Circuit (CompositionInput (paddingSize n)) (Fin (paddingSize n))) :
    (powerOfTwoCompositionCircuit.{u} n C).constantBits ≤
      C.constantBits + (monicReductionCircuit.{u} n).constantBits := by
  by_cases hn : n = 0
  · simp [powerOfTwoCompositionCircuit, hn, Circuit.constantBits]
  · rw [powerOfTwoCompositionCircuit, if_neg hn, paddedCompositionCircuit_constantBits]
end AlmostLinear
end
section
namespace AlmostLinear
def balancedExponentCeiling (k m : ℕ) : ℕ :=
  k / m + if k % m = 0 then 0 else 1
def balancedParameterCount (k : ℕ) : ℕ := max 1 (Nat.sqrt k)
theorem balancedParameterCount_pos (k : ℕ) : 0 < balancedParameterCount k := by
  simp [balancedParameterCount]
@[simp] theorem balancedParameterCount_zero : balancedParameterCount 0 = 1 := by
  simp [balancedParameterCount]
@[simp] theorem balancedExponentCeiling_zero :
    balancedExponentCeiling 0 (balancedParameterCount 0) = 0 := by
  simp [balancedExponentCeiling]
theorem balancedParameterCount_le_sqrt_add_one (k : ℕ) :
    balancedParameterCount k ≤ Nat.sqrt k + 1 := by
  unfold balancedParameterCount
  exact max_le (by omega) (Nat.le_succ _)
theorem balancedParameterCount_le_k (k : ℕ) (hk : 0 < k) :
    balancedParameterCount k ≤ k := by
  have hs : 1 ≤ Nat.sqrt k := by
    have hp := Nat.sqrt_pos.mpr hk
    omega
  rw [balancedParameterCount, max_eq_right hs]
  exact Nat.sqrt_le_self k
theorem balancedParameterCount_eq_sqrt (k : ℕ) (hk : 0 < k) :
    balancedParameterCount k = Nat.sqrt k := by
  have hs : 1 ≤ Nat.sqrt k := by
    have hp := Nat.sqrt_pos.mpr hk
    omega
  exact max_eq_right hs
theorem balancedExponentCeiling_sqrt_bound (k : ℕ) (hk : 0 < k) :
    balancedExponentCeiling k (balancedParameterCount k) ≤ Nat.sqrt k + 2 := by
  have hs : 1 ≤ Nat.sqrt k := by
    have hp := Nat.sqrt_pos.mpr hk
    omega
  rw [balancedParameterCount_eq_sqrt k hk]
  have hkroot := Nat.lt_succ_sqrt k
  have hkbound : k ≤ (Nat.sqrt k + 2) * Nat.sqrt k := by nlinarith
  have hq : k / Nat.sqrt k ≤ Nat.sqrt k + 2 := by
    apply Nat.div_le_of_le_mul
    simpa [Nat.mul_comm] using hkbound
  by_cases hr : k % Nat.sqrt k = 0
  · simp [balancedExponentCeiling, hr, hq]
  · have hq' : k / Nat.sqrt k < Nat.sqrt k + 2 := by
      by_contra hn
      have heq : k / Nat.sqrt k = Nat.sqrt k + 2 := by omega
      have hlow := Nat.div_mul_le_self k (Nat.sqrt k)
      rw [heq] at hlow
      have heqk : k = (Nat.sqrt k + 2) * Nat.sqrt k := by omega
      have hmod : (Nat.sqrt k + 2) * Nat.sqrt k % Nat.sqrt k = 0 := by
        rw [Nat.mul_comm]
        exact Nat.mul_mod_right (Nat.sqrt k) (Nat.sqrt k + 2)
      have hrzero : k % Nat.sqrt k = 0 := by
        calc
          k % Nat.sqrt k = ((Nat.sqrt k + 2) * Nat.sqrt k) % Nat.sqrt k :=
            congrArg (fun x => x % Nat.sqrt k) heqk
          _ = 0 := hmod
      exact hr hrzero
    simp [balancedExponentCeiling, hr]
    omega
theorem balancedExponentCeiling_sqrt_bound_all (k : ℕ) :
    balancedExponentCeiling k (balancedParameterCount k) ≤ Nat.sqrt k + 2 := by
  by_cases hk : k = 0
  · subst k
    norm_num [balancedParameterCount, balancedExponentCeiling]
  · exact balancedExponentCeiling_sqrt_bound k (Nat.pos_of_ne_zero hk)
theorem balancedParameterCount_add_ceiling_le (k : ℕ) :
    balancedParameterCount k +
        balancedExponentCeiling k (balancedParameterCount k) ≤
      4 * (Nat.sqrt k + 1) := by
  by_cases hk : k = 0
  · subst k
    norm_num [balancedParameterCount, balancedExponentCeiling]
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have hm := balancedParameterCount_eq_sqrt k hkpos
    have hc := balancedExponentCeiling_sqrt_bound k hkpos
    have hc' : balancedExponentCeiling k (Nat.sqrt k) ≤ Nat.sqrt k + 2 := by
      simpa [hm] using hc
    rw [hm]
    omega
def balancedExponents (k m : ℕ) : List ℕ :=
  List.replicate (k % m) (k / m + 1) ++
    List.replicate (m - k % m) (k / m)
theorem balancedExponents_length (k m : ℕ) (hm : 0 < m) :
    (balancedExponents k m).length = m := by
  have hrem : k % m ≤ m := Nat.le_of_lt (Nat.mod_lt k hm)
  simp [balancedExponents, Nat.add_sub_of_le hrem]
theorem balancedExponents_sum (k m : ℕ) :
    (balancedExponents k m).sum = k := by
  by_cases hm : m = 0
  · subst m
    simp [balancedExponents]
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    have hrem : k % m ≤ m := Nat.le_of_lt (Nat.mod_lt k hmpos)
    simp only [balancedExponents, List.sum_append, List.sum_replicate]
    calc
    k % m * (k / m + 1) + (m - k % m) * (k / m) =
        k % m + (k % m + (m - k % m)) * (k / m) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
          ac_rfl
    _ = k % m + m * (k / m) := by
      rw [Nat.add_sub_of_le hrem]
    _ = k := Nat.mod_add_div k m
theorem balancedExponents_le_ceiling (k m : ℕ) :
    ∀ e ∈ balancedExponents k m, e ≤ balancedExponentCeiling k m := by
  intro e he
  simp only [balancedExponents, List.mem_append, List.mem_replicate] at he
  rcases he with ⟨_, heq⟩ | ⟨_, heq⟩
  · subst e
    have hrem : k % m ≠ 0 := by omega
    simp [balancedExponentCeiling, hrem]
  · subst e
    simp [balancedExponentCeiling]
theorem balancedExponents_pos (k m : ℕ) (hm : 0 < m) (hmk : m ≤ k) :
    ∀ e ∈ balancedExponents k m, 0 < e := by
  intro e he
  have hq : 0 < k / m := Nat.div_pos hmk hm
  simp only [balancedExponents, List.mem_append, List.mem_replicate] at he
  rcases he with ⟨_, heq⟩ | ⟨_, heq⟩
  · subst e
    omega
  · subst e
    exact hq
theorem balancedRadices_ge_two (k m : ℕ) (hm : 0 < m) (hmk : m ≤ k) :
    ∀ d ∈ dyadicRadices (balancedExponents k m), 2 ≤ d := by
  intro d hd
  simp only [dyadicRadices, List.mem_map] at hd
  rcases hd with ⟨e, he, rfl⟩
  have hp := balancedExponents_pos k m hm hmk e he
  simpa using (Nat.pow_le_pow_right (n := 2) (by norm_num : 0 < 2) hp)
theorem digitDegree_dyadicRadices_eq_sum (es : List ℕ) :
    digitDegree (dyadicRadices es) = (es.map (fun e => 2 ^ e - 1)).sum := by
  induction es with
  | nil =>
    simp [digitDegree, dyadicRadices]
    try (intro i _; exact absurd i.isLt (by simp))
  | cons e es ih =>
    have hcons : digitDegree (2 ^ e :: dyadicRadices es) =
        (2 ^ e - 1) + digitDegree (dyadicRadices es) := by
      unfold digitDegree
      change (∑ i : Fin ((dyadicRadices es).length + 1),
        (finiteRadix (2 ^ e :: dyadicRadices es) i - 1)) =
        (2 ^ e - 1) + ∑ i : Fin (dyadicRadices es).length,
          (finiteRadix (dyadicRadices es) i - 1)
      rw [Fin.sum_univ_succ]
      simp [finiteRadix]
    simpa [dyadicRadices] using hcons.trans (by rw [ih])
theorem balancedDigitDegree_tight_le (k m : ℕ) (hm : 0 < m) :
    digitDegree (dyadicRadices (balancedExponents k m)) ≤
      m * (2 ^ balancedExponentCeiling k m - 1) := by
  have hle : ∀ e ∈ balancedExponents k m,
      2 ^ e - 1 ≤ 2 ^ balancedExponentCeiling k m - 1 := by
    intro e he
    have he' := balancedExponents_le_ceiling k m e he
    have hp : 2 ^ e ≤ 2 ^ balancedExponentCeiling k m :=
      Nat.pow_le_pow_right (by omega) he'
    exact Nat.sub_le_sub_right hp 1
  have hsum_gen (xs : List ℕ)
      (hx : ∀ e ∈ xs, 2 ^ e - 1 ≤ 2 ^ balancedExponentCeiling k m - 1) :
      (xs.map (fun e => 2 ^ e - 1)).sum ≤
        (xs.map (fun _ => 2 ^ balancedExponentCeiling k m - 1)).sum := by
    induction xs with
    | nil => simp
    | cons e rest ih =>
      simp only [List.map_cons, List.sum_cons]
      apply Nat.add_le_add
      · exact hx e (by simp)
      · apply ih
        intro x hxmem
        exact hx x (by simp [hxmem])
  have hsum := hsum_gen (balancedExponents k m) hle
  have hconstant_gen (xs : List ℕ) :
      (xs.map (fun _ => 2 ^ balancedExponentCeiling k m - 1)).sum =
        xs.length * (2 ^ balancedExponentCeiling k m - 1) := by
    induction xs with
    | nil => simp
    | cons e rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [ih, Nat.add_mul]
      omega
  have hconstant := hconstant_gen (balancedExponents k m)
  calc
    digitDegree (dyadicRadices (balancedExponents k m)) =
        ((balancedExponents k m).map (fun e => 2 ^ e - 1)).sum :=
          digitDegree_dyadicRadices_eq_sum _
    _ ≤ (balancedExponents k m).length * (2 ^ balancedExponentCeiling k m - 1) :=
          hsum.trans_eq hconstant
    _ = m * (2 ^ balancedExponentCeiling k m - 1) := by
          rw [balancedExponents_length k m hm]
theorem balancedDigitDegree_le (k m : ℕ) (hm : 0 < m) :
    digitDegree (dyadicRadices (balancedExponents k m)) ≤
      m * 2 ^ balancedExponentCeiling k m := by
  calc
    _ ≤ m * (2 ^ balancedExponentCeiling k m - 1) :=
      balancedDigitDegree_tight_le k m hm
    _ ≤ m * 2 ^ balancedExponentCeiling k m :=
      Nat.mul_le_mul_left m (Nat.sub_le _ _)
theorem balancedDigitPrecision_le (k m : ℕ) (hm : 0 < m) :
    digitPrecision (dyadicRadices (balancedExponents k m)) ≤
      m * 2 ^ balancedExponentCeiling k m := by
  have hD := balancedDigitDegree_tight_le k m hm
  have hm1 : 1 ≤ m := hm
  have hp1 : 1 ≤ 2 ^ balancedExponentCeiling k m := by
    exact Nat.one_le_pow _ 2 (by norm_num)
  have hprod : m * (2 ^ balancedExponentCeiling k m - 1) + 1 ≤
      m * 2 ^ balancedExponentCeiling k m := by
    calc
      m * (2 ^ balancedExponentCeiling k m - 1) + 1 ≤
          m * (2 ^ balancedExponentCeiling k m - 1) + m :=
            Nat.add_le_add_left hm1 _
      _ = m * ((2 ^ balancedExponentCeiling k m - 1) + 1) := by
            rw [Nat.mul_add]
            simp
      _ = m * 2 ^ balancedExponentCeiling k m := by
            rw [Nat.sub_add_cancel hp1]
  have hD' : digitDegree (dyadicRadices (balancedExponents k m)) + 1 ≤
      m * (2 ^ balancedExponentCeiling k m - 1) + 1 :=
    Nat.add_le_add_right hD 1
  simpa [digitPrecision] using hD'.trans hprod
theorem balancedRadices_capacity (k m : ℕ) :
    MixedRadix.capacity (dyadicRadices (balancedExponents k m)) = 2 ^ k := by
  rw [dyadicRadices_capacity, balancedExponents_sum k m]
end AlmostLinear
end
section
namespace AlmostLinear
def balancedPrecision (k : ℕ) : ℕ :=
  digitPrecision (dyadicRadices (balancedExponents k (balancedParameterCount k)))
theorem nat_le_two_pow (r : ℕ) : r ≤ 2 ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hone : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
    calc
      r + 1 ≤ 2 ^ r + 1 := Nat.succ_le_succ ih
      _ ≤ 2 ^ r + 2 ^ r := Nat.add_le_add_left hone _
      _ = 2 ^ (r + 1) := by rw [Nat.pow_succ]; omega
end AlmostLinear
end


