-- Prove2me | solution 1 for LL_S148BVWeighted.leaf_tau_sq_div_totient_moment
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-07T04:32:18.970635+00:00
-- url     : https://prove2.me/submissions/60e57595-af3e-4fe3-8cd8-fe1e36df57c8

import Mathlib
open scoped BigOperators
namespace DivisorMoment

theorem divisor_count_submultiplicative (d m : ℕ) (hd : d ≠ 0) (hm : m ≠ 0) :
    (d*m).divisors.card ≤ d.divisors.card*m.divisors.card := by
  classical
  let S := d.divisors ×ˢ m.divisors
  have H : (d*m).divisors ⊆ S.image (fun a : ℕ×ℕ => a.1*a.2) := by
    intro x hx
    obtain ⟨a,b,ha,hb,hx'⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.dvd_of_mem_divisors hx)
    exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨ha,hd⟩,Nat.mem_divisors.mpr ⟨hb,hm⟩⟩,hx'.symm⟩
  exact (Finset.card_le_card H).trans (Finset.card_image_le.trans (by simp [S]))

abbrev FactorTuple := ℕ × ℕ × ℕ × ℕ
abbrev DivisorPair := Σ _ : ℕ, ℕ × ℕ

def factorTuple (x : DivisorPair) : FactorTuple :=
  let n := x.1
  let a := x.2.1
  let b := x.2.2
  (a.gcd b, a / a.gcd b, b / a.gcd b, n / a.lcm b)

def tupleProduct (w : FactorTuple) : ℕ :=
  w.1 * (w.2.1 * (w.2.2.1 * w.2.2.2))

def recoverPair (w : FactorTuple) : DivisorPair :=
  ⟨tupleProduct w,(w.1*w.2.1,w.1*w.2.2.1)⟩

theorem tupleProduct_factorTuple {n a b : ℕ} (ha : a ∈ n.divisors) (hb : b ∈ n.divisors) :
    tupleProduct (factorTuple ⟨n,(a,b)⟩) = n := by
  let g := a.gcd b
  let l := a.lcm b
  have hga : g * (a/g) = a := by
    rw [mul_comm]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hgb : g * (b/g) = b := by
    rw [mul_comm]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hgl : g*l=a*b := Nat.gcd_mul_lcm _ _
  have hG : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_mem_divisors ha)
  have hl : l = g*(a/g)*(b/g) := by
    apply Nat.eq_of_mul_eq_mul_left hG
    calc g*l = a*b := hgl
    _ = (g*(a/g))*(g*(b/g)) := by rw [hga,hgb]
    _ = g*(g*(a/g)*(b/g)) := by ring
  have hprod : l*(n/l)=n := by
    rw [mul_comm]
    exact Nat.div_mul_cancel (Nat.lcm_dvd (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb))
  change g*((a/g)*((b/g)*(n/l)))=n
  calc _ = (g*(a/g)*(b/g))*(n/l) := by ring
    _ = n := by rw [← hl,hprod]

theorem recoverPair_factorTuple {n a b : ℕ} (ha : a ∈ n.divisors) (hb : b ∈ n.divisors) :
    recoverPair (factorTuple ⟨n,(a,b)⟩) = ⟨n,(a,b)⟩ := by
  unfold recoverPair
  rw [tupleProduct_factorTuple ha hb]
  congr 1
  simp only [factorTuple,Prod.mk.injEq]
  exact ⟨mul_comm _ _ |>.trans (Nat.div_mul_cancel (Nat.gcd_dvd_left a b)),
    mul_comm _ _ |>.trans (Nat.div_mul_cancel (Nat.gcd_dvd_right a b))⟩

def divisorPairs (Q : ℕ) : Finset DivisorPair :=
  (Finset.Icc 1 Q).sigma (fun n => n.divisors ×ˢ n.divisors)

def tupleBox (Q : ℕ) : Finset FactorTuple :=
  Finset.Icc 1 Q ×ˢ (Finset.Icc 1 Q ×ˢ (Finset.Icc 1 Q ×ˢ Finset.Icc 1 Q))

theorem factorTuple_injOn (Q : ℕ) :
    Set.InjOn factorTuple (divisorPairs Q : Set DivisorPair) := by
  rintro ⟨n,a,b⟩ hn ⟨m,c,d⟩ hm h
  have h' := congrArg recoverPair h
  simp only [Finset.mem_coe,divisorPairs,Finset.mem_sigma,Finset.mem_product] at hn hm
  rwa [recoverPair_factorTuple hn.2.1 hn.2.2,recoverPair_factorTuple hm.2.1 hm.2.2] at h'

theorem factorTuple_mem_box {Q : ℕ} {x : DivisorPair} (hx : x ∈ divisorPairs Q) :
    factorTuple x ∈ tupleBox Q := by
  rcases x with ⟨n,a,b⟩
  simp only [divisorPairs,Finset.mem_sigma,Finset.mem_product,Finset.mem_Icc] at hx
  obtain ⟨⟨hn₁,hnQ⟩,ha,hb⟩ := hx
  have E := tupleProduct_factorTuple ha hb
  have hp : 0 < tupleProduct (factorTuple ⟨n,(a,b)⟩) := by rw [E]; omega
  change 0 < (a.gcd b)*((a/(a.gcd b))*((b/(a.gcd b))*(n/(a.lcm b)))) at hp
  have hg : 0 < a.gcd b := Nat.pos_of_ne_zero (fun E => by simp [E] at hp)
  have ha' : 0 < a / a.gcd b := Nat.pos_of_ne_zero (fun E => by simp [E] at hp)
  have hb' : 0 < b / a.gcd b := Nat.pos_of_ne_zero (fun E => by simp [E] at hp)
  have hn' : 0 < n / a.lcm b := Nat.pos_of_ne_zero (fun E => by simp [E] at hp)
  have haQ := (Nat.divisor_le ha).trans hnQ
  have hbQ := (Nat.divisor_le hb).trans hnQ
  simp only [tupleBox, factorTuple,Finset.mem_product,Finset.mem_Icc]
  exact ⟨⟨hg,(Nat.le_of_dvd (Nat.pos_of_mem_divisors ha) (Nat.gcd_dvd_left a b)).trans haQ⟩,
    ⟨⟨ha',(Nat.div_le_self _ _).trans haQ⟩,⟨⟨hb',(Nat.div_le_self _ _).trans hbQ⟩,
    ⟨hn',(Nat.div_le_self _ _).trans hnQ⟩⟩⟩⟩

noncomputable def H (Q : ℕ) : ℝ := ∑ d ∈ Finset.Icc 1 Q, (d : ℝ)⁻¹

theorem H_le_log (Q : ℕ) : H Q ≤ 1 + Real.log Q := by
  simpa only [H,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log Q

theorem tupleBoxSum (Q : ℕ) :
    (∑ w ∈ tupleBox Q, (tupleProduct w : ℝ)⁻¹) = H Q ^4 := by
  have hinv (w : FactorTuple) : (tupleProduct w : ℝ)⁻¹ =
      (w.1 : ℝ)⁻¹ * ((w.2.1 : ℝ)⁻¹ * ((w.2.2.1 : ℝ)⁻¹ * (w.2.2.2 : ℝ)⁻¹)) := by
    simp [tupleProduct,mul_comm,mul_left_comm,mul_assoc]
  calc
    _ = H Q * (H Q * (H Q * H Q)) := by
      simp only [tupleBox,Finset.sum_product,hinv,H,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro c hc
      apply Finset.sum_congr rfl
      intro d hd
      ring
    _ = _ := by ring

theorem divisor_square_harmonic (Q : ℕ) :
    (∑ n ∈ Finset.Icc 1 Q, (n.divisors.card : ℝ)^2 / (n : ℝ)) ≤ H Q ^4 := by
  classical
  have Hsub : (divisorPairs Q).image factorTuple ⊆ tupleBox Q := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    exact factorTuple_mem_box hx
  calc
    _ = ∑ n ∈ Finset.Icc 1 Q, ∑ _ ∈ n.divisors ×ˢ n.divisors, (n : ℝ)⁻¹ := by
      simp only [Finset.sum_const,Finset.card_product,nsmul_eq_mul,Nat.cast_mul,div_eq_mul_inv,pow_two]
    _ = ∑ x ∈ divisorPairs Q, (x.1 : ℝ)⁻¹ := by rw [divisorPairs,Finset.sum_sigma]
    _ = ∑ w ∈ (divisorPairs Q).image factorTuple, (tupleProduct w : ℝ)⁻¹ := by
      rw [Finset.sum_image (factorTuple_injOn Q)]
      apply Finset.sum_congr rfl
      intro x hx
      rcases x with ⟨n,a,b⟩
      simp only [divisorPairs,Finset.mem_sigma,Finset.mem_product] at hx
      rw [tupleProduct_factorTuple hx.2.1 hx.2.2]
    _ ≤ ∑ w ∈ tupleBox Q, (tupleProduct w : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg Hsub (fun w h₁ h₂ => by positivity)
    _ = _ := tupleBoxSum Q

#print axioms divisor_count_submultiplicative
#print axioms divisor_square_harmonic
end DivisorMoment

namespace DivisorMoment
open scoped BigOperators
open Classical

def squarefreeDivisors (n : ℕ) : Finset ℕ := n.divisors.filter Squarefree
def squarefreeRange (Q : ℕ) : Finset ℕ := (Finset.Icc 1 Q).filter Squarefree

noncomputable def phiWeight (d : ℕ) : ℝ := (2 : ℝ)^d.primeFactors.card / (d : ℝ)
noncomputable def coeff (d : ℕ) : ℝ := (8 : ℝ)^d.primeFactors.card / (d : ℝ)^2
noncomputable def tauTerm (n : ℕ) : ℝ := (n.divisors.card : ℝ)^2 / (n : ℝ)
noncomputable def desired (n : ℕ) : ℝ := (n.divisors.card : ℝ)^2 / (n.totient : ℝ)

theorem divisor_count_squarefree {d : ℕ} (hd : d ≠ 0) (hs : Squarefree d) :
    d.divisors.card = 2^d.primeFactors.card := by
  rw [Nat.card_divisors hd]
  trans ∏ _ ∈ d.primeFactors, (2:ℕ)
  · apply Finset.prod_congr rfl
    intro p hp
    have H := Nat.factorization_eq_one_of_squarefree hs
      (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    rw [H]
  · simp

theorem outer_nonneg (d : ℕ) : 0 ≤ coeff d := by unfold coeff; positivity
theorem inner_nonneg (d : ℕ) : 0 ≤ tauTerm d := by unfold tauTerm; positivity

theorem pointwise_from_totient_ratio (n : ℕ) (hn : 0 < n)
    (ht : (n : ℝ)/(n.totient : ℝ) ≤ ∑ d ∈ squarefreeDivisors n, phiWeight d) :
    desired n ≤ ∑ d ∈ squarefreeDivisors n, coeff d * tauTerm (n/d) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hφ : (0:ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.2 hn
  calc
    desired n = tauTerm n * ((n : ℝ)/(n.totient : ℝ)) := by
      unfold desired tauTerm
      field_simp
    _ ≤ tauTerm n * ∑ d ∈ squarefreeDivisors n, phiWeight d :=
      mul_le_mul_of_nonneg_left ht (inner_nonneg n)
    _ = ∑ d ∈ squarefreeDivisors n, tauTerm n * phiWeight d := by rw [Finset.mul_sum]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro d hd
      have h := Finset.mem_filter.mp hd
      let m := n/d
      have hd0 := Nat.pos_of_mem_divisors h.1
      have hm0 : 0 < m := Nat.div_pos (Nat.divisor_le h.1) hd0
      have hN : d*m=n := by rw [mul_comm]; exact Nat.div_mul_cancel (Nat.dvd_of_mem_divisors h.1)
      have hdR : (0:ℝ) < d := by exact_mod_cast hd0
      have hmR : (0:ℝ) < m := by exact_mod_cast hm0
      have hNR : (d:ℝ)*(m:ℝ) = n := by exact_mod_cast hN
      have hτ : (n.divisors.card : ℝ) ≤ (d.divisors.card : ℝ)*(m.divisors.card : ℝ) := by
        exact_mod_cast (show n.divisors.card ≤ d.divisors.card*m.divisors.card by
          simpa only [hN] using divisor_count_submultiplicative d m hd0.ne' hm0.ne')
      have hτ2 := pow_le_pow_left₀ (Nat.cast_nonneg n.divisors.card) hτ 2
      have hdc : (d.divisors.card : ℝ) = (2:ℝ)^d.primeFactors.card := by
        exact_mod_cast divisor_count_squarefree hd0.ne' h.2
      change tauTerm n * phiWeight d ≤ coeff d*tauTerm m
      calc
        _ ≤ ((d.divisors.card : ℝ)*(m.divisors.card : ℝ))^2 / (n:ℝ)*phiWeight d :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hτ2 hnR.le) (by unfold phiWeight; positivity)
        _ = _ := by
          unfold phiWeight coeff tauTerm
          rw [hdc,← hNR]
          have hp : ((2 : ℝ)^d.primeFactors.card)^2*(2 : ℝ)^d.primeFactors.card =
              (8 : ℝ)^d.primeFactors.card := by
            rw [pow_two, ← mul_pow, ← mul_pow]
            norm_num
          rw [mul_pow]
          field_simp
          nlinarith only [hp]

def coneSource (Q : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.Icc 1 Q).sigma squarefreeDivisors

def coneEncode (a : Σ _ : ℕ, ℕ) : ℕ × ℕ := (a.2,a.1/a.2)

theorem coneEncode_injOn (Q : ℕ) :
    Set.InjOn coneEncode (coneSource Q : Set (Σ _ : ℕ, ℕ)) := by
  let inv (p : ℕ×ℕ) : Σ _ : ℕ, ℕ := ⟨p.2*p.1,p.1⟩
  have H (a : Σ _ : ℕ, ℕ) (ha : a ∈ coneSource Q) : inv (coneEncode a) = a := by
    rcases a with ⟨n,d⟩
    simp only [coneSource,Finset.mem_sigma,squarefreeDivisors,Finset.mem_filter] at ha
    simp [inv,coneEncode,Nat.div_mul_cancel (Nat.dvd_of_mem_divisors ha.2.1)]
  intro a ha b hb E
  have E' := congrArg inv E
  rwa [H a ha,H b hb] at E'

theorem coneEncode_mem {Q : ℕ} {a : Σ _ : ℕ, ℕ} (ha : a ∈ coneSource Q) :
    coneEncode a ∈ squarefreeRange Q ×ˢ Finset.Icc 1 Q := by
  rcases a with ⟨n,d⟩
  simp only [coneSource,Finset.mem_sigma,squarefreeDivisors,Finset.mem_filter,Finset.mem_Icc] at ha
  have h := ha.2.1
  have hd := Nat.pos_of_mem_divisors h
  have hdiv := Nat.divisor_le h
  simp only [coneEncode,squarefreeRange,Finset.mem_product,Finset.mem_filter,Finset.mem_Icc]
  exact ⟨⟨⟨hd,hdiv.trans ha.1.2⟩,ha.2.2⟩,
    ⟨Nat.div_pos hdiv hd,(Nat.div_le_self _ _).trans ha.1.2⟩⟩

theorem bound_cone (Q : ℕ) :
    (∑ n ∈ Finset.Icc 1 Q, ∑ d ∈ squarefreeDivisors n, coeff d * tauTerm (n/d)) ≤
      (∑ d ∈ squarefreeRange Q, coeff d) * ∑ m ∈ Finset.Icc 1 Q, tauTerm m := by
  have Hsub : (coneSource Q).image coneEncode ⊆ squarefreeRange Q ×ˢ Finset.Icc 1 Q := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    exact coneEncode_mem ha
  calc
    _ = ∑ a ∈ coneSource Q, coeff a.2 * tauTerm (a.1/a.2) := by rw [coneSource,Finset.sum_sigma]
    _ = ∑ x ∈ (coneSource Q).image coneEncode, coeff x.1*tauTerm x.2 := by
      rw [Finset.sum_image (coneEncode_injOn Q)]
      rfl
    _ ≤ ∑ x ∈ squarefreeRange Q ×ˢ Finset.Icc 1 Q, coeff x.1*tauTerm x.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg Hsub (fun x _ _ => mul_nonneg (outer_nonneg _) (inner_nonneg _))
    _ = _ := by
      rw [Finset.sum_product,Finset.sum_mul]
      simp only [Finset.mul_sum]

theorem full_moment_from_squarefree_weights
    (ratio : ∀ n : ℕ, 0 < n →
      (n:ℝ)/(n.totient : ℝ) ≤ ∑ d ∈ squarefreeDivisors n, phiWeight d)
    (outer : ∃ K : ℝ, 0 ≤ K ∧ ∀ Q : ℕ, ∑ d ∈ squarefreeRange Q, coeff d ≤ K) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ Q : ℕ,
      ∑ q ∈ Finset.Icc 1 Q, (q.divisors.card : ℝ)^2 / (q.totient : ℝ) ≤
        K*(1+Real.log Q)^4 := by
  obtain ⟨K,hK,hKB⟩ := outer
  refine ⟨K,hK,?_⟩
  intro Q
  have hH : 0 ≤ H Q := Finset.sum_nonneg (fun _ _ => by positivity)
  have hInner := divisor_square_harmonic Q
  have hOuter : 0 ≤ ∑ d ∈ squarefreeRange Q, coeff d :=
    Finset.sum_nonneg (fun d _ => outer_nonneg d)
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 Q, ∑ d ∈ squarefreeDivisors n, coeff d*tauTerm (n/d) := by
      apply Finset.sum_le_sum
      intro n hn
      have Hp : 0 < n := (Finset.mem_Icc.mp hn).1
      exact pointwise_from_totient_ratio n Hp (ratio n Hp)
    _ ≤ (∑ d ∈ squarefreeRange Q, coeff d) * ∑ m ∈ Finset.Icc 1 Q, tauTerm m := bound_cone Q
    _ ≤ (∑ d ∈ squarefreeRange Q, coeff d) * H Q^4 := mul_le_mul_of_nonneg_left hInner hOuter
    _ ≤ K*(H Q^4) := mul_le_mul_of_nonneg_right (hKB Q) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH (H_le_log Q) 4) hK

#print axioms divisor_count_squarefree
#print axioms pointwise_from_totient_ratio
#print axioms bound_cone
#print axioms full_moment_from_squarefree_weights
end DivisorMoment


open Finset
open scoped Classical
namespace LL_S148BVWeighted

lemma sf_prime_product {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    Squarefree (∏ p ∈ s, p) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq ↦ ?_)
    fun p hp ↦ (hs p hp).squarefree
  change IsRelPrime p q
  rw [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq

lemma sf_weight_product {d k : ℕ} (hd : Squarefree d) (a : ℝ) :
    (∏ p ∈ d.primeFactors, a / (p : ℝ)^k) = a^d.primeFactors.card / (d : ℝ)^k := by
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.prod_pow, ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree hd]

lemma sf_totient_ratio_product (n : ℕ) (hn : 0 < n) :
    (n : ℝ) / (n.totient : ℝ) ≤ ∏ p ∈ n.primeFactors, (1 + 2 / (p : ℝ)) := by
  have he : (n.totient : ℝ) * (∏ p ∈ n.primeFactors, (p : ℝ)) =
      (n : ℝ) * ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    have h := congrArg (fun x : ℕ => (x : ℝ)) (Nat.totient_mul_prod_primeFactors n)
    push_cast at h
    convert h using 2
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
  have hpos : 0 < ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    apply Finset.prod_pos
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  have ht : 0 < (n.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  calc
    (n : ℝ) / (n.totient : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
      rw [Finset.prod_div_distrib, div_eq_div_iff ht.ne' hpos.ne']
      linarith only [he]
    _ ≤ _ := by
      apply Finset.prod_le_prod
      · intro p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        exact div_nonneg (by linarith) (by linarith)
      · intro p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have hpp : 0 < (p : ℝ) := by linarith
        have hpm : 0 < (p : ℝ) - 1 := by linarith
        apply (div_le_iff₀ hpm).mpr
        field_simp
        nlinarith

lemma sf_totient_ratio_bound (n : ℕ) (hn : 0 < n) :
    (n : ℝ) / (n.totient : ℝ) ≤
      ∑ d ∈ n.divisors.filter Squarefree, (2 : ℝ)^d.primeFactors.card / (d : ℝ) := by
  refine (sf_totient_ratio_product n hn).trans ?_
  rw [Finset.prod_one_add]
  apply le_of_eq
  apply Finset.sum_bij (fun s _ => ∏ p ∈ s, p)
  · intro s hs
    have hsub := Finset.mem_powerset.mp hs
    have hp : ∀ p ∈ s, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd n), hn.ne'⟩, sf_prime_product hp⟩
  · intro s hs t ht he
    have hp : ∀ p ∈ s, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs hp)
    have hq : ∀ p ∈ t, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp ht hp)
    simpa only [Nat.primeFactors_prod hp, Nat.primeFactors_prod hq] using congrArg Nat.primeFactors he
  · intro d hd
    have h := Finset.mem_filter.mp hd
    exact ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors h.1) hn.ne'), Nat.prod_primeFactors_of_squarefree h.2⟩
  · intro s hs
    have hp : ∀ p ∈ s, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs hp)
    have h := sf_weight_product (k := 1) (sf_prime_product hp) 2
    rw [Nat.primeFactors_prod hp] at h
    rw [Nat.primeFactors_prod hp]
    simpa only [pow_one] using h

#print axioms sf_totient_ratio_bound
lemma sf_uniform_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : ℕ,
    ∑ d ∈ (Finset.Icc 1 Q).filter Squarefree,
      (8 : ℝ)^d.primeFactors.card / (d : ℝ)^2 ≤ C := by
  let f : ℕ → ℝ := fun p => 8 / (p : ℝ)^2
  have hf : ∀ p, 0 ≤ f p := fun p => by dsimp [f]; positivity
  have hsum : Summable f := by
    have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)
    simpa [f, div_eq_mul_inv] using h.mul_left (8 : ℝ)
  refine ⟨Real.exp (∑' p, f p), (Real.exp_pos _).le, ?_⟩
  intro Q
  let D := (Finset.Icc 1 Q).filter Squarefree
  let P := (Finset.Icc 1 Q).filter Nat.Prime
  have hsub : D.image Nat.primeFactors ⊆ P.powerset := by
    intro s hs
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hs
    apply Finset.mem_powerset.mpr
    intro p hp
    have hd' := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ d := (Nat.mem_primeFactors.mp hp).2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.one_le, (Nat.le_of_dvd (by omega) hpd).trans hd'.2⟩, hprime⟩
  calc
    ∑ d ∈ D, (8 : ℝ)^d.primeFactors.card / (d : ℝ)^2 =
        ∑ s ∈ D.image Nat.primeFactors, ∏ p ∈ s, f p := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro d hd
        exact (sf_weight_product (k := 2) (Finset.mem_filter.mp hd).2 8).symm
      · intro a ha b hb hab
        rw [← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp ha).2,
          ← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hb).2, hab]
    _ ≤ ∑ s ∈ P.powerset, ∏ p ∈ s, f p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => Finset.prod_nonneg (fun p _ => hf p))
    _ = ∏ p ∈ P, (1 + f p) := (Finset.prod_one_add P).symm
    _ ≤ Real.exp (∑ p ∈ P, f p) := Real.prod_one_add_le_exp_sum P hf
    _ ≤ Real.exp (∑' p, f p) := Real.exp_le_exp.mpr (hsum.sum_le_tsum P (fun p _ => hf p))

#print axioms sf_uniform_bound

end LL_S148BVWeighted


namespace DivisorMoment
open scoped BigOperators

theorem phiWeight_bound (n : ℕ) (hn : 0 < n) :
    (n : ℝ)/(n.totient : ℝ) ≤ ∑ d ∈ squarefreeDivisors n, phiWeight d := by
  simpa only [squarefreeDivisors,phiWeight] using LL_S148BVWeighted.sf_totient_ratio_bound n hn

theorem coeff_partial_sum_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ Q : ℕ, ∑ d ∈ squarefreeRange Q, coeff d ≤ K := by
  simpa only [squarefreeRange,coeff] using LL_S148BVWeighted.sf_uniform_bound

end DivisorMoment


theorem solution :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ Q : ℕ,
      ∑ q ∈ Finset.Icc 1 Q, (q.divisors.card : ℝ) ^ 2 / (q.totient : ℝ) ≤
        K * (1 + Real.log Q) ^ 4 :=
  DivisorMoment.full_moment_from_squarefree_weights DivisorMoment.phiWeight_bound DivisorMoment.coeff_partial_sum_bound

#print axioms solution
