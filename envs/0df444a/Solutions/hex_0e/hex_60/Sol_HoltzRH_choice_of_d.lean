-- Prove2me | solution 1 for HoltzRH.choice_of_d
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-04T19:20:18.656018+00:00
-- url     : https://prove2.me/submissions/18c50abc-6c08-4dc4-af55-373aff650282
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_bb.hex_cc.Def_HoltzRH
import Theorems.hex_52.hex_cc.Thm_HoltzRH_twisted_L_approx
import Theorems.hex_50.hex_28.Thm_HoltzRH_heath_brown_large_sieve

/-!
# Holtz, "The Riemann Hypothesis for humans" (arXiv:2612.03144), Lemma 3.1 (choice of `d`)

Sketch: imports the child statements `HoltzRH.twisted_L_approx` (approximate functional
equation for `L(s, ψχ_d)`) and `HoltzRH.heath_brown_large_sieve` (Heath-Brown 1995, Thm 1).
Everything else is proved here: mollifier algebra, the divisor bound, reduction of the Jacobi
symbol to odd squarefree moduli, a one-dimensional Sobolev (Gallagher) bound for Dirichlet
polynomials on `[Re ρ, 1]`, the mean-square estimate, and the final count.
-/

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3


/-! ## Part A -/
namespace HoltzRH.ChoiceD
open Finset

/-! ## Mollifier coefficients -/

/-- `c_k = ∑_{n m = k, n ≤ V, m ≤ U} μ(m)`. -/
def cf (U V k : ℕ) : ℤ :=
  ∑ p ∈ (Icc 1 V ×ˢ Icc 1 U).filter (fun p => p.1 * p.2 = k), ArithmeticFunction.moebius p.2

lemma prod_expand {N : ℕ} (χ : DirichletCharacter ℂ N) (U V : ℕ) (s : ℂ) :
    (∑ n ∈ Icc 1 V, χ (n : ZMod N) * (n : ℂ) ^ (-s)) *
        (∑ m ∈ Icc 1 U, (ArithmeticFunction.moebius m : ℂ) * χ (m : ZMod N) * (m : ℂ) ^ (-s)) =
      ∑ k ∈ Icc 1 (U * V), (cf U V k : ℂ) * χ (k : ZMod N) * (k : ℂ) ^ (-s) := by
  rw [sum_mul_sum, ← sum_product']
  have hmaps : ∀ p ∈ Icc 1 V ×ˢ Icc 1 U, p.1 * p.2 ∈ Icc 1 (U * V) := by
    intro p hp
    simp only [mem_product, mem_Icc] at hp
    simp only [mem_Icc]
    constructor
    · exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    · rw [mul_comm U V]; exact Nat.mul_le_mul hp.1.2 hp.2.2
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun k _ => ?_
  unfold cf
  push_cast
  rw [sum_mul, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  have hk : p.1 * p.2 = k := (mem_filter.1 hp).2
  rw [← hk]
  push_cast
  rw [map_mul, Complex.natCast_mul_natCast_cpow]
  ring

lemma sum_divisors_moebius (k : ℕ) (hk : 1 ≤ k) :
    ∑ i ∈ k.divisors, ArithmeticFunction.moebius i = if k = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f k) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply] at h
  rw [h, ArithmeticFunction.one_apply]

lemma cf_small (U V k : ℕ) (hUV : U ≤ V) (hk1 : 1 ≤ k) (hkU : k ≤ U) :
    cf U V k = if k = 1 then 1 else 0 := by
  rw [← sum_divisors_moebius k hk1, cf]
  refine sum_nbij' (fun p => p.2) (fun i => (k / i, i)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_coe, mem_filter, mem_product, mem_Icc] at hp
    simp only [mem_coe, Nat.mem_divisors]
    exact ⟨⟨p.1, by rw [← hp.2]; ring⟩, by omega⟩
  · intro i hi
    simp only [mem_coe, Nat.mem_divisors] at hi
    obtain ⟨⟨j, hj⟩, -⟩ := hi
    have hi0 : 0 < i := Nat.pos_of_ne_zero (by rintro rfl; simp at hj; omega)
    have hj0 : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; simp at hj; omega)
    have hji : k / i = j := by rw [hj, Nat.mul_div_cancel_left _ hi0]
    have hik : i ≤ k := by rw [hj]; exact Nat.le_mul_of_pos_right _ hj0
    have hjk : j ≤ k := by rw [hj]; exact Nat.le_mul_of_pos_left _ hi0
    simp only [mem_coe, mem_filter, mem_product, mem_Icc]
    rw [hji]
    refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by rw [hj]; ring⟩
  · intro p hp
    simp only [mem_coe, mem_filter, mem_product, mem_Icc] at hp
    have h2 : 0 < p.2 := by omega
    ext
    · simp only; rw [← hp.2, Nat.mul_div_cancel _ h2]
    · rfl
  · intro i _; rfl
  · intro p _; rfl

lemma cf_one (U V : ℕ) (hU : 1 ≤ U) (hUV : U ≤ V) : cf U V 1 = 1 := by
  rw [cf_small U V 1 hUV le_rfl hU]; simp

lemma abs_cf_le (U V k : ℕ) (hk : 1 ≤ k) : |(cf U V k : ℝ)| ≤ (k.divisors.card : ℝ) := by
  unfold cf
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ p ∈ (Icc 1 V ×ˢ Icc 1 U).filter (fun p => p.1 * p.2 = k),
      |((ArithmeticFunction.moebius p.2 : ℤ) : ℝ)| ≤ 1 := by
    intro p _
    have := ArithmeticFunction.abs_moebius_le_one (n := p.2)
    exact_mod_cast this
  refine (sum_le_sum h1).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_one]
  have hcard : ((Icc 1 V ×ˢ Icc 1 U).filter (fun p => p.1 * p.2 = k)).card ≤ k.divisors.card := by
    apply card_le_card_of_injOn (fun p : ℕ × ℕ => p.2)
    · intro p hp
      simp only [mem_coe, mem_filter, mem_product, mem_Icc] at hp
      simp only [mem_coe, Nat.mem_divisors]
      exact ⟨⟨p.1, by rw [← hp.2]; ring⟩, by omega⟩
    · intro p hp q hq hpq
      simp only [mem_coe, mem_filter, mem_product, mem_Icc] at hp hq
      have hpq' : p.2 = q.2 := hpq
      have h2 : 0 < p.2 := by omega
      ext
      · have : p.1 * p.2 = q.1 * p.2 := by rw [hp.2, hpq', hq.2]
        exact Nat.eq_of_mul_eq_mul_right h2 this
      · exact hpq'
  exact_mod_cast hcard

end HoltzRH.ChoiceD


/-! ## Part B -/
namespace HoltzRH.ChoiceD
open Finset

/-! ## The divisor bound `τ(n) ≪_ε n^ε` -/

lemma prime_factor_bound (ε : ℝ) (hε : 0 < ε) (p e : ℕ) (hp : p.Prime) :
    ((e : ℝ) + 1) ≤ (if p < ⌈(2 : ℝ) ^ (1 / ε)⌉₊ then 1 + 1 / (ε * Real.log 2) else 1) *
      ((p : ℝ) ^ e) ^ ε := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) ≤ p := by linarith
  have hpow : ((p : ℝ) ^ e) ^ ε = ((p : ℝ) ^ ε) ^ e := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0, ← Real.rpow_natCast, ← Real.rpow_mul hp0,
      mul_comm]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  split_ifs with h
  · -- small primes
    have h1 : ((2 : ℝ) ^ ε) ^ e ≤ ((p : ℝ) ^ ε) ^ e := by
      gcongr
    have h2 : ((2 : ℝ) ^ ε) ^ e = Real.exp (Real.log 2 * (ε * e)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num)]
    have h3 : 1 + Real.log 2 * (ε * e) ≤ Real.exp (Real.log 2 * (ε * e)) := by
      have := Real.add_one_le_exp (Real.log 2 * (ε * e)); linarith
    rw [hpow]
    have he : (0 : ℝ) ≤ e := e.cast_nonneg
    have hK : (e : ℝ) + 1 ≤ (1 + 1 / (ε * Real.log 2)) * (1 + Real.log 2 * (ε * e)) := by
      have hεl : 0 < ε * Real.log 2 := mul_pos hε hl2
      have : (1 / (ε * Real.log 2)) * (Real.log 2 * (ε * e)) = e := by
        field_simp
      nlinarith [mul_nonneg (le_of_lt (one_div_pos.2 hεl)) (le_of_lt hεl), mul_pos hl2 hε,
        mul_nonneg (mul_nonneg hl2.le hε.le) he]
    refine hK.trans ?_
    gcongr
    linarith
  · -- large primes: `p^ε ≥ 2`
    push Not at h
    have hN : (2 : ℝ) ^ (1 / ε) ≤ p := (Nat.le_ceil _).trans (by exact_mod_cast h)
    have h2 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
              rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ ε := by gcongr
    rw [one_mul, hpow]
    calc (e : ℝ) + 1 ≤ 2 ^ e := by
          have := one_add_mul_le_pow (a := (1 : ℝ)) (by norm_num) e
          norm_num at this; linarith
      _ ≤ ((p : ℝ) ^ ε) ^ e := by gcongr

lemma divisor_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set N₀ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  set K : ℝ := 1 + 1 / (ε * Real.log 2)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 1 ≤ K := by
    have : 0 ≤ 1 / (ε * Real.log 2) := by positivity
    linarith
  refine ⟨K ^ N₀, by positivity, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  set g : ℕ → ℝ := fun p => if p < N₀ then K else 1
  have hg : ∀ p, 0 ≤ g p := fun p => by simp only [g]; split_ifs <;> linarith
  rw [Nat.card_divisors hn0]
  push_cast
  have hprod : ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) ≤
      ∏ p ∈ n.primeFactors, (g p * ((p : ℝ) ^ (n.factorization p)) ^ ε) := by
    apply prod_le_prod
    · intro p _; positivity
    · intro p hp
      exact prime_factor_bound ε hε p _ (Nat.prime_of_mem_primeFactors hp)
  refine hprod.trans ?_
  rw [prod_mul_distrib]
  have hn_eq : (n : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod, Nat.support_factorization]
    push_cast; rfl
  have hpow : ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ ε = (n : ℝ) ^ ε := by
    rw [hn_eq, Real.finsetProd_rpow]
    intro p _; positivity
  rw [hpow]
  gcongr
  · have hgprod : ∏ p ∈ n.primeFactors, g p = K ^ (n.primeFactors.filter (· < N₀)).card := by
      simp only [g]
      rw [prod_ite, prod_const, prod_const_one, mul_one]
    rw [hgprod]
    apply pow_le_pow_right₀ hK
    calc (n.primeFactors.filter (· < N₀)).card ≤ (range N₀).card := by
          apply card_le_card
          intro p hp
          simp only [mem_filter] at hp
          simpa using hp.2
      _ = N₀ := card_range _

end HoltzRH.ChoiceD


/-! ## Part C -/
namespace HoltzRH.ChoiceD
open Finset

/-! ## Odd squarefree part and the Jacobi symbol -/

/-- A squarefree `a` with `k = b² a`. -/
noncomputable def sqfPart (k : ℕ) : ℕ := Classical.choose (Nat.sq_mul_squarefree k)

lemma sqfPart_spec (k : ℕ) : ∃ b : ℕ, b ^ 2 * sqfPart k = k ∧ Squarefree (sqfPart k) :=
  Classical.choose_spec (Nat.sq_mul_squarefree k)

/-- The odd squarefree part of `k`: `k = osf k · 2^e · b²`, `e ∈ {0,1}`. -/
noncomputable def osf (k : ℕ) : ℕ := if Even (sqfPart k) then sqfPart k / 2 else sqfPart k

lemma osf_spec (k : ℕ) (hk : 1 ≤ k) : Odd (osf k) ∧ Squarefree (osf k) ∧
    ∃ b e : ℕ, 1 ≤ b ∧ b ≤ k ∧ e < 2 ∧ k = osf k * 2 ^ e * b ^ 2 := by
  obtain ⟨b, hb, hsq⟩ := sqfPart_spec k
  set a := sqfPart k with ha
  have ha0 : a ≠ 0 := by rintro h; rw [h] at hb; simp at hb; omega
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb; omega
  have hbk : b ≤ k := by
    rw [← hb]
    calc b ≤ b ^ 2 := by nlinarith [Nat.one_le_iff_ne_zero.2 hb0]
      _ ≤ b ^ 2 * a := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero ha0)
  unfold osf
  rw [← ha]
  split_ifs with he
  · obtain ⟨c, hc⟩ := he
    have hc2 : a / 2 = c := by omega
    rw [hc2]
    refine ⟨?_, ?_, b, 1, Nat.one_le_iff_ne_zero.2 hb0, hbk, by norm_num, ?_⟩
    · rcases Nat.even_or_odd c with ⟨t, ht⟩ | hodd
      · exfalso
        have : 2 * 2 ∣ a := ⟨t, by omega⟩
        have := hsq 2 this
        simp at this
      · exact hodd
    · exact hsq.squarefree_of_dvd ⟨2, by omega⟩
    · rw [← hb, hc]; ring
  · rw [Nat.not_even_iff_odd] at he
    exact ⟨he, hsq, b, 0, Nat.one_le_iff_ne_zero.2 hb0, hbk, by norm_num, by rw [← hb]; ring⟩

lemma osf_pos (k : ℕ) (hk : 1 ≤ k) : 1 ≤ osf k := by
  obtain ⟨h, -⟩ := osf_spec k hk
  obtain ⟨t, ht⟩ := h; omega

lemma osf_le (k : ℕ) (hk : 1 ≤ k) : osf k ≤ k := by
  obtain ⟨-, -, b, e, hb, -, -, hkeq⟩ := osf_spec k hk
  conv_rhs => rw [hkeq]
  rw [mul_assoc]
  exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by positivity) (by positivity))

lemma jac_two (d : ℕ) (hd8 : d % 8 = 7) : jacobiSym 2 d = 1 := by
  have hodd : Odd d := Nat.odd_iff.2 (by omega)
  rw [jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight]
  simp [hd8, show d % 2 = 1 by omega]

lemma jac_osf (d k : ℕ) (hd : d.Prime) (hd8 : d % 8 = 7) (hk : 1 ≤ k) (hkd : k < d) :
    jacobiSym (k : ℤ) d = jacobiSym (osf k : ℤ) d := by
  obtain ⟨-, -, b, e, hb, hbk, -, hkeq⟩ := osf_spec k hk
  have hcop : Int.gcd (b : ℤ) d = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hd).2
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
  conv_lhs => rw [hkeq]
  push_cast
  rw [jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.pow_left, jacobiSym.pow_left,
    jac_two d hd8, jacobiSym.sq_one hcop]
  simp

/-! ## Fibre sums -/

lemma fiber_sum (X n : ℕ) (σ : ℝ) (hσ : 0 ≤ σ) :
    ∑ k ∈ (Icc 1 X).filter (fun k => osf k = n), (k : ℝ) ^ (-σ) ≤
      2 * (n : ℝ) ^ (-σ) * ∑ b ∈ Icc 1 X, (b : ℝ) ^ (-(2 * σ)) := by
  set g : ℕ × ℕ → ℕ := fun q => n * 2 ^ q.2 * q.1 ^ 2
  have hsub : (Icc 1 X).filter (fun k => osf k = n) ⊆ (Icc 1 X ×ˢ range 2).image g := by
    intro k hk
    simp only [mem_filter, mem_Icc] at hk
    obtain ⟨-, -, b, e, hb, hbk, he, hkeq⟩ := osf_spec k hk.1.1
    simp only [mem_image, mem_product, mem_Icc, mem_range]
    exact ⟨(b, e), ⟨⟨hb, by omega⟩, he⟩, by simp only [g]; rw [hkeq, hk.2]⟩
  calc ∑ k ∈ (Icc 1 X).filter (fun k => osf k = n), (k : ℝ) ^ (-σ)
      ≤ ∑ k ∈ (Icc 1 X ×ˢ range 2).image g, (k : ℝ) ^ (-σ) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ q ∈ Icc 1 X ×ˢ range 2, ((g q : ℕ) : ℝ) ^ (-σ) :=
        sum_image_le_of_nonneg (fun _ _ => by positivity)
    _ ≤ ∑ q ∈ Icc 1 X ×ˢ range 2, (n : ℝ) ^ (-σ) * (q.1 : ℝ) ^ (-(2 * σ)) := by
        apply sum_le_sum
        intro q _
        simp only [g]
        push_cast
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity)]
        have h1 : ((2 : ℝ) ^ q.2) ^ (-σ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by norm_num)) (by linarith)
        have h2 : ((q.1 : ℝ) ^ 2) ^ (-σ) = (q.1 : ℝ) ^ (-(2 * σ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          ring_nf
        rw [h2]
        have h3 : 0 ≤ (n : ℝ) ^ (-σ) := by positivity
        have h4 : 0 ≤ (q.1 : ℝ) ^ (-(2 * σ)) := by positivity
        calc (n : ℝ) ^ (-σ) * ((2 : ℝ) ^ q.2) ^ (-σ) * (q.1 : ℝ) ^ (-(2 * σ))
            ≤ (n : ℝ) ^ (-σ) * 1 * (q.1 : ℝ) ^ (-(2 * σ)) := by gcongr
          _ = _ := by ring
    _ = 2 * (n : ℝ) ^ (-σ) * ∑ b ∈ Icc 1 X, (b : ℝ) ^ (-(2 * σ)) := by
        rw [sum_product]
        simp only [sum_const, card_range, nsmul_eq_mul]
        rw [mul_sum]
        refine sum_congr rfl fun b _ => ?_
        push_cast; ring

end HoltzRH.ChoiceD


/-! ## Part D -/
namespace HoltzRH.ChoiceD
open Finset

/-! ## Dirichlet polynomials on the real line and a one-dimensional Sobolev (Gallagher) bound -/

/-- `∑_{1 ≤ k ≤ X} w_k k^{-s}`. -/
noncomputable def DP (X : ℕ) (w : ℕ → ℂ) (s : ℂ) : ℂ := ∑ k ∈ Icc 1 X, w k * (k : ℂ) ^ (-s)

lemma hasDerivAt_cpow_neg (k : ℕ) (hk : 1 ≤ k) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (k : ℂ) ^ (-(t : ℂ))) ((k : ℂ) ^ (-(t : ℂ)) * (-Complex.log k)) t := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have h := ((hasDerivAt_id' (t : ℂ)).neg.const_cpow (c := (k : ℂ)) (Or.inl hk0)).comp_ofReal
  exact h.congr_deriv (by simp only [Pi.neg_apply]; ring)

lemma DP_hasDerivAt (X : ℕ) (w : ℕ → ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => DP X w t) (DP X (fun k => w k * -Complex.log k) t) t := by
  have h : ∀ k ∈ Icc 1 X, HasDerivAt (fun t : ℝ => w k * (k : ℂ) ^ (-(t : ℂ)))
      (w k * -Complex.log k * (k : ℂ) ^ (-(t : ℂ))) t := by
    intro k hk
    have hk1 : 1 ≤ k := (mem_Icc.1 hk).1
    exact ((hasDerivAt_cpow_neg k hk1 t).const_mul (w k)).congr_deriv (by ring)
  have e : (fun t : ℝ => DP X w t) = ∑ k ∈ Icc 1 X, (fun t : ℝ => w k * (k : ℂ) ^ (-(t : ℂ))) := by
    ext t'
    simp [DP, Finset.sum_apply]
  rw [e]
  exact HasDerivAt.sum h

lemma DP_continuous (X : ℕ) (w : ℕ → ℂ) : Continuous (fun t : ℝ => DP X w t) :=
  continuous_iff_continuousAt.2 fun t => (DP_hasDerivAt X w t).continuousAt

lemma gallagher (f f' : ℝ → ℂ) (hf : ∀ t, HasDerivAt f (f' t) t) (hc : Continuous f')
    (a b x : ℝ) (hax : a ≤ x) (hxb : x ≤ b) :
    ‖f x‖ ^ 2 ≤ ‖f a‖ ^ 2 + ∫ t in a..b, (‖f t‖ ^ 2 + ‖f' t‖ ^ 2) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hg : ∀ t, HasDerivAt (fun t => ‖f t‖ ^ 2) (2 * inner ℝ (f t) (f' t)) t :=
    fun t => (hf t).norm_sq
  have hgc : Continuous (fun t => 2 * inner ℝ (f t) (f' t)) :=
    continuous_const.mul (hfc.inner hc)
  have hhc : Continuous (fun t => ‖f t‖ ^ 2 + ‖f' t‖ ^ 2) := by fun_prop
  have hint : ∫ t in a..x, 2 * inner ℝ (f t) (f' t) = ‖f x‖ ^ 2 - ‖f a‖ ^ 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg t) (hgc.intervalIntegrable _ _)
  have hle : ∫ t in a..x, 2 * inner ℝ (f t) (f' t) ≤ ∫ t in a..x, (‖f t‖ ^ 2 + ‖f' t‖ ^ 2) := by
    apply intervalIntegral.integral_mono_on hax (hgc.intervalIntegrable _ _)
      (hhc.intervalIntegrable _ _)
    intro t _
    have h1 := real_inner_le_norm (f t) (f' t)
    nlinarith [sq_nonneg (‖f t‖ - ‖f' t‖)]
  have hmono : ∫ t in a..x, (‖f t‖ ^ 2 + ‖f' t‖ ^ 2) ≤ ∫ t in a..b, (‖f t‖ ^ 2 + ‖f' t‖ ^ 2) := by
    apply intervalIntegral.integral_mono_interval le_rfl hax hxb
    · exact Filter.Eventually.of_forall fun t => by simp only [Pi.zero_apply]; positivity
    · exact hhc.intervalIntegrable _ _
  linarith

end HoltzRH.ChoiceD


/-! ## Part E -/
namespace HoltzRH.ChoiceD
open Finset

/-! ## Mean-square bound via the large sieve -/

/-- The convergent `p`-series constant `∑ n^{-(1+κ)}`. -/
noncomputable def Tc (κ : ℝ) : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (1 + κ))⁻¹

lemma pseries_le (κ : ℝ) (hκ : 0 < κ) (X : ℕ) :
    ∑ b ∈ Icc 1 X, (b : ℝ) ^ (-(1 + κ)) ≤ Tc κ := by
  have hs : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + κ))⁻¹) :=
    Real.summable_nat_rpow_inv.2 (by linarith)
  calc ∑ b ∈ Icc 1 X, (b : ℝ) ^ (-(1 + κ)) = ∑ b ∈ Icc 1 X, ((b : ℝ) ^ (1 + κ))⁻¹ := by
        refine sum_congr rfl fun b _ => ?_
        rw [Real.rpow_neg (by positivity)]
    _ ≤ Tc κ := hs.sum_le_tsum _ (fun _ _ => by positivity)

lemma Tc_nonneg (κ : ℝ) : 0 ≤ Tc κ := tsum_nonneg fun _ => by positivity

/-- Odd squarefree numbers in `[1, X]`. -/
def OS (X : ℕ) : Finset ℕ := (Icc 1 X).filter (fun n => Odd n ∧ Squarefree n)

lemma coef_sq_bound (κ A : ℝ) (hκ : 0 < κ) (hA : 0 ≤ A) (U X : ℕ) (hU : 1 ≤ U) (a : ℕ → ℂ)
    (ha0 : ∀ k, k ≤ U → a k = 0)
    (ha : ∀ k ∈ Icc 1 X, ‖a k‖ ≤ A * (k : ℝ) ^ (-(1 / 2 + 3 * κ / 4))) :
    ∑ n ∈ OS X, ‖∑ k ∈ (Icc 1 X).filter (fun k => osf k = n), a k‖ ^ 2 ≤
      4 * A ^ 2 * Tc κ ^ 3 * (U : ℝ) ^ (-(κ / 2)) := by
  have hU0 : (0 : ℝ) < U := by exact_mod_cast hU
  set σ' : ℝ := 1 / 2 + κ / 2 with hσ'
  have hT := Tc_nonneg κ
  have hpt : ∀ n ∈ Icc 1 X, ‖∑ k ∈ (Icc 1 X).filter (fun k => osf k = n), a k‖ ≤
      A * (U : ℝ) ^ (-(κ / 4)) * (2 * (n : ℝ) ^ (-σ') * Tc κ) := by
    intro n hn
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ (Icc 1 X).filter (fun k => osf k = n), ‖a k‖
        ≤ ∑ k ∈ (Icc 1 X).filter (fun k => osf k = n),
            A * (U : ℝ) ^ (-(κ / 4)) * (k : ℝ) ^ (-σ') := by
          apply sum_le_sum
          intro k hk
          have hkX : k ∈ Icc 1 X := (mem_filter.1 hk).1
          by_cases hkU : k ≤ U
          · rw [ha0 k hkU, norm_zero]; positivity
          · push Not at hkU
            have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
            refine (ha k hkX).trans ?_
            have e1 : (k : ℝ) ^ (-(1 / 2 + 3 * κ / 4)) = (k : ℝ) ^ (-σ') * (k : ℝ) ^ (-(κ / 4)) := by
              rw [← Real.rpow_add hk0]; congr 1; rw [hσ']; ring
            have e2 : (k : ℝ) ^ (-(κ / 4)) ≤ (U : ℝ) ^ (-(κ / 4)) :=
              Real.rpow_le_rpow_of_nonpos hU0 (by exact_mod_cast hkU.le) (by linarith)
            rw [e1]
            have : 0 ≤ (k : ℝ) ^ (-σ') := by positivity
            calc A * ((k : ℝ) ^ (-σ') * (k : ℝ) ^ (-(κ / 4)))
                ≤ A * ((k : ℝ) ^ (-σ') * (U : ℝ) ^ (-(κ / 4))) := by gcongr
              _ = _ := by ring
      _ = A * (U : ℝ) ^ (-(κ / 4)) * ∑ k ∈ (Icc 1 X).filter (fun k => osf k = n),
            (k : ℝ) ^ (-σ') := by rw [mul_sum]
      _ ≤ A * (U : ℝ) ^ (-(κ / 4)) * (2 * (n : ℝ) ^ (-σ') * Tc κ) := by
          gcongr
          refine (fiber_sum X n σ' (by positivity)).trans ?_
          gcongr
          have := pseries_le κ hκ X
          calc ∑ b ∈ Icc 1 X, (b : ℝ) ^ (-(2 * σ')) = ∑ b ∈ Icc 1 X, (b : ℝ) ^ (-(1 + κ)) := by
                congr 1; ext b; congr 1; rw [hσ']; ring
            _ ≤ Tc κ := this
  calc ∑ n ∈ OS X, ‖∑ k ∈ (Icc 1 X).filter (fun k => osf k = n), a k‖ ^ 2
      ≤ ∑ n ∈ Icc 1 X, (4 * A ^ 2 * Tc κ ^ 2 * (U : ℝ) ^ (-(κ / 2))) * (n : ℝ) ^ (-(1 + κ)) := by
        refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans ?_
        apply sum_le_sum
        intro n hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (mem_Icc.1 hn).1
        have h := hpt n hn
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
        refine h2.trans (le_of_eq ?_)
        have eU : ((U : ℝ) ^ (-(κ / 4))) ^ 2 = (U : ℝ) ^ (-(κ / 2)) := by
          rw [sq, ← Real.rpow_add hU0]; ring_nf
        have en : ((n : ℝ) ^ (-σ')) ^ 2 = (n : ℝ) ^ (-(1 + κ)) := by
          rw [sq, ← Real.rpow_add hn0]; congr 1; rw [hσ']; ring
        calc (A * (U : ℝ) ^ (-(κ / 4)) * (2 * (n : ℝ) ^ (-σ') * Tc κ)) ^ 2
            = 4 * A ^ 2 * Tc κ ^ 2 * ((U : ℝ) ^ (-(κ / 4))) ^ 2 * ((n : ℝ) ^ (-σ')) ^ 2 := by ring
          _ = _ := by rw [eU, en]
    _ = (4 * A ^ 2 * Tc κ ^ 2 * (U : ℝ) ^ (-(κ / 2))) * ∑ n ∈ Icc 1 X, (n : ℝ) ^ (-(1 + κ)) := by
        rw [mul_sum]
    _ ≤ (4 * A ^ 2 * Tc κ ^ 2 * (U : ℝ) ^ (-(κ / 2))) * Tc κ := by
        gcongr; exact pseries_le κ hκ X
    _ = 4 * A ^ 2 * Tc κ ^ 3 * (U : ℝ) ^ (-(κ / 2)) := by ring

/-- The shape of Heath-Brown's large sieve (the imported child statement). -/
def HBProp (ε C : ℝ) : Prop :=
  ∀ M N : ℕ, 1 ≤ M → 1 ≤ N → ∀ a : ℕ → ℂ,
      ∑ m ∈ (Icc 1 M).filter (fun m => Odd m ∧ Squarefree m),
          ‖∑ n ∈ (Icc 1 N).filter (fun n => Odd n ∧ Squarefree n),
              a n * ((jacobiSym n m : ℤ) : ℂ)‖ ^ 2
        ≤ C * ((M : ℝ) * N) ^ ε * ((M : ℝ) + N) *
            ∑ n ∈ (Icc 1 N).filter (fun n => Odd n ∧ Squarefree n), ‖a n‖ ^ 2

lemma LS_bound (κ ε C : ℝ) (hκ : 0 < κ) (hε : 0 < ε) (hHB : HBProp ε C) (Z A : ℝ) (hZ : 1 ≤ Z)
    (hA : 0 ≤ A) (U X : ℕ) (hU : 1 ≤ U) (hX : 1 ≤ X) (hXZ : (X : ℝ) ≤ Z) (a : ℕ → ℂ)
    (ha0 : ∀ k, k ≤ U → a k = 0)
    (ha : ∀ k ∈ Icc 1 X, ‖a k‖ ≤ A * (k : ℝ) ^ (-(1 / 2 + 3 * κ / 4)))
    (D : Finset ℕ) (hD : ∀ d ∈ D, d.Prime ∧ d % 8 = 7 ∧ Z < d ∧ (d : ℝ) ≤ 2 * Z) :
    ∑ d ∈ D, ‖∑ k ∈ Icc 1 X, a k * ((jacobiSym k d : ℤ) : ℂ)‖ ^ 2 ≤
      |C| * (2 * Z * Z) ^ ε * (3 * Z) * (4 * A ^ 2 * Tc κ ^ 3 * (U : ℝ) ^ (-(κ / 2))) := by
  set M := ⌊2 * Z⌋₊ with hM
  set b : ℕ → ℂ := fun n => ∑ k ∈ (Icc 1 X).filter (fun k => osf k = n), a k with hb
  have hM1 : 1 ≤ M := Nat.le_floor (by push_cast; linarith)
  -- Step 1: reduce to odd squarefree
  have hstep1 : ∀ d ∈ D, ∑ k ∈ Icc 1 X, a k * ((jacobiSym k d : ℤ) : ℂ) =
      ∑ n ∈ OS X, b n * ((jacobiSym n d : ℤ) : ℂ) := by
    intro d hd
    obtain ⟨hdp, hd8, hZd, -⟩ := hD d hd
    have h1 : ∑ k ∈ Icc 1 X, a k * ((jacobiSym k d : ℤ) : ℂ) =
        ∑ k ∈ Icc 1 X, a k * ((jacobiSym (osf k) d : ℤ) : ℂ) := by
      refine sum_congr rfl fun k hk => ?_
      have hk1 := (mem_Icc.1 hk).1
      have hkd : k < d := by
        have : (k : ℝ) < d := by
          have : (k : ℝ) ≤ X := by exact_mod_cast (mem_Icc.1 hk).2
          linarith
        exact_mod_cast this
      rw [jac_osf d k hdp hd8 hk1 hkd]
    rw [h1]
    have hmaps : ∀ k ∈ Icc 1 X, osf k ∈ OS X := by
      intro k hk
      have hk1 := (mem_Icc.1 hk).1
      obtain ⟨ho, hs, -⟩ := osf_spec k hk1
      simp only [OS, mem_filter, mem_Icc]
      exact ⟨⟨osf_pos k hk1, (osf_le k hk1).trans (mem_Icc.1 hk).2⟩, ho, hs⟩
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun n _ => ?_
    simp only [hb, sum_mul]
    refine sum_congr rfl fun k hk => ?_
    rw [(mem_filter.1 hk).2]
  have hsub : D ⊆ OS M := by
    intro d hd
    obtain ⟨hdp, hd8, -, hd2⟩ := hD d hd
    simp only [OS, mem_filter, mem_Icc]
    exact ⟨⟨hdp.one_le, Nat.le_floor hd2⟩, Nat.odd_iff.2 (by omega), Irreducible.squarefree hdp⟩
  have hbsq := coef_sq_bound κ A hκ hA U X hU a ha0 ha
  have hS0 : 0 ≤ ∑ n ∈ OS X, ‖b n‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  calc ∑ d ∈ D, ‖∑ k ∈ Icc 1 X, a k * ((jacobiSym k d : ℤ) : ℂ)‖ ^ 2
      = ∑ d ∈ D, ‖∑ n ∈ OS X, b n * ((jacobiSym n d : ℤ) : ℂ)‖ ^ 2 :=
        sum_congr rfl fun d hd => by rw [hstep1 d hd]
    _ ≤ ∑ m ∈ OS M, ‖∑ n ∈ OS X, b n * ((jacobiSym n m : ℤ) : ℂ)‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ C * ((M : ℝ) * X) ^ ε * ((M : ℝ) + X) * ∑ n ∈ OS X, ‖b n‖ ^ 2 := hHB M X hM1 hX b
    _ ≤ |C| * ((M : ℝ) * X) ^ ε * ((M : ℝ) + X) * ∑ n ∈ OS X, ‖b n‖ ^ 2 := by
        gcongr; exact le_abs_self C
    _ ≤ |C| * (2 * Z * Z) ^ ε * (3 * Z) * (4 * A ^ 2 * Tc κ ^ 3 * (U : ℝ) ^ (-(κ / 2))) := by
        have hM2 : (M : ℝ) ≤ 2 * Z := Nat.floor_le (by linarith)
        gcongr
        all_goals nlinarith

end HoltzRH.ChoiceD


/-! ## Part F -/
namespace HoltzRH.ChoiceD

section QT
open GRHLean
open _root_.ArithmeticFunction _root_.DirichletCharacter _root_.Complex _root_.Set _root_.Filter _root_.MeasureTheory _root_.Metric _root_.ProbabilityTheory _root_.Nat _root_.Set.Nat _root_.Filter.Nat _root_.Topology _root_.ComplexOrder _root_.AnalyticOnNhd _root_.Real _root_.GRHLean.Calc

variable {N : ℕ} (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]

lemma quadTwist_apply (n : ℤ) : quadTwist χ d n = χ n * legendreSym d n :=
  show _ = _ * (chiK d).ringHomComp (algebraMap ..) n by  grind [quadTwist, MulChar.mul_apply,
  changeLevel_eq_cast_of_dvd', apply_eq_zero_iff, IsCoprime.mul_right]

end QT

open Finset

lemma qt_nat (ψ : DirichletCharacter ℂ Q) (d : ℕ) [Fact d.Prime] (k : ℕ) :
    GRHLean.quadTwist ψ d (k : ZMod (Q * d)) = ψ (k : ZMod Q) * ((jacobiSym k d : ℤ) : ℂ) := by
  have h := quadTwist_apply ψ d (k : ℤ)
  simp only [Int.cast_natCast] at h
  rw [h, jacobiSym.legendreSym.to_jacobiSym]

/-- Coefficients of `P_d` (without the quadratic character): `c_k ψ(k)` for `k > U`. -/
noncomputable def cc (ψ : DirichletCharacter ℂ Q) (U V k : ℕ) : ℂ :=
  (if k ≤ U then 0 else (cf U V k : ℂ)) * ψ (k : ZMod Q)

/-- `P_d(s) = L_V(s) M_U(s) - 1` as a Dirichlet polynomial. -/
noncomputable def Pw (ψ : DirichletCharacter ℂ Q) (U V d : ℕ) : ℕ → ℂ :=
  fun k => cc ψ U V k * ((jacobiSym k d : ℤ) : ℂ)

lemma norm_cc_le (ψ : DirichletCharacter ℂ Q) (U V k : ℕ) (hk : 1 ≤ k) :
    ‖cc ψ U V k‖ ≤ (k.divisors.card : ℝ) := by
  unfold cc
  rw [norm_mul]
  have hψ : ‖ψ (k : ZMod Q)‖ ≤ 1 := DirichletCharacter.norm_le_one ψ _
  split_ifs
  · simp
  · have h1 : ‖((cf U V k : ℤ) : ℂ)‖ ≤ (k.divisors.card : ℝ) := by
      rw [Complex.norm_intCast]
      have := abs_cf_le U V k hk
      push_cast at this ⊢
      exact this
    calc ‖((cf U V k : ℤ) : ℂ)‖ * ‖ψ (k : ZMod Q)‖ ≤ (k.divisors.card : ℝ) * 1 := by
          gcongr
      _ = _ := mul_one _

lemma norm_cpow_le (k : ℕ) (hk : 1 ≤ k) (s : ℂ) (β : ℝ) (hβ : β ≤ s.re) :
    ‖(k : ℂ) ^ (-s)‖ ≤ (k : ℝ) ^ (-β) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  simp only [Complex.neg_re]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk) (by linarith)

lemma zero_imp (ψ : DirichletCharacter ℂ Q) (d : ℕ) [Fact d.Prime] [NeZero d] (s : ℂ)
    (hs : 0 ≤ s.re) (U V : ℕ) (hU : 1 ≤ U) (hUV : U ≤ V) (E : ℝ)
    (hA : ‖DirichletCharacter.LFunction (GRHLean.quadTwist ψ d) s -
        ∑ n ∈ Icc 1 V, GRHLean.quadTwist ψ d (n : ZMod (Q * d)) * (n : ℂ) ^ (-s)‖ ≤ E)
    (hL : DirichletCharacter.LFunction (GRHLean.quadTwist ψ d) s = 0) (hEU : E * U ≤ 1 / 2) :
    1 / 2 ≤ ‖DP (U * V) (Pw ψ U V d) s‖ := by
  set ξ := GRHLean.quadTwist ψ d
  set As := ∑ n ∈ Icc 1 V, ξ (n : ZMod (Q * d)) * (n : ℂ) ^ (-s)
  set Mo := ∑ m ∈ Icc 1 U, (ArithmeticFunction.moebius m : ℂ) * ξ (m : ZMod (Q * d)) *
    (m : ℂ) ^ (-s)
  have hMo : ‖Mo‖ ≤ U := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ m ∈ Icc 1 U, ‖(ArithmeticFunction.moebius m : ℂ) * ξ (m : ZMod (Q * d)) *
          (m : ℂ) ^ (-s)‖ ≤ ∑ m ∈ Icc 1 U, (1 : ℝ) := by
          apply sum_le_sum
          intro m hm
          have hm1 := (mem_Icc.1 hm).1
          rw [norm_mul, norm_mul]
          have h1 : ‖(ArithmeticFunction.moebius m : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_intCast]
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          have h2 : ‖ξ (m : ZMod (Q * d))‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
          have h3 : ‖(m : ℂ) ^ (-s)‖ ≤ 1 := by
            refine (norm_cpow_le m hm1 s 0 hs).trans ?_
            simp
          calc ‖(ArithmeticFunction.moebius m : ℂ)‖ * ‖ξ (m : ZMod (Q * d))‖ * ‖(m : ℂ) ^ (-s)‖
              ≤ 1 * 1 * 1 := by gcongr
            _ = 1 := by ring
      _ = U := by simp
  have hprod : As * Mo = ∑ k ∈ Icc 1 (U * V), (cf U V k : ℂ) * ξ (k : ZMod (Q * d)) *
      (k : ℂ) ^ (-s) := prod_expand ξ U V s
  have hX : 1 ≤ U * V := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hsplit : ∑ k ∈ Icc 1 (U * V), (cf U V k : ℂ) * ξ (k : ZMod (Q * d)) * (k : ℂ) ^ (-s) =
      1 + DP (U * V) (Pw ψ U V d) s := by
    unfold DP Pw cc
    have e1 : ∀ k ∈ Icc 1 (U * V), (cf U V k : ℂ) * ξ (k : ZMod (Q * d)) * (k : ℂ) ^ (-s) =
        (if k ≤ U then (cf U V k : ℂ) else 0) * ξ (k : ZMod (Q * d)) * (k : ℂ) ^ (-s) +
        (if k ≤ U then 0 else (cf U V k : ℂ)) * ψ (k : ZMod Q) * ((jacobiSym k d : ℤ) : ℂ) *
          (k : ℂ) ^ (-s) := by
      intro k _
      rw [show ξ (k : ZMod (Q * d)) = _ from qt_nat ψ d k]
      split_ifs <;> ring
    rw [sum_congr rfl e1, sum_add_distrib]
    congr 1
    rw [sum_eq_single 1]
    · rw [if_pos hU, cf_one U V hU hUV]
      simp
    · intro k hk hk1
      split_ifs with hkU
      · rw [cf_small U V k hUV (mem_Icc.1 hk).1 hkU, if_neg hk1]; simp
      · simp
    · intro h; exact absurd (mem_Icc.2 ⟨le_rfl, hX⟩) h
  have hE0 : 0 ≤ E := (norm_nonneg _).trans hA
  have hkey : (As - DirichletCharacter.LFunction ξ s) * Mo - DP (U * V) (Pw ψ U V d) s = 1 := by
    rw [hL, sub_zero, hprod, hsplit]; ring
  have h1 : (1 : ℝ) ≤ ‖(As - DirichletCharacter.LFunction ξ s) * Mo‖ +
      ‖DP (U * V) (Pw ψ U V d) s‖ := by
    have := norm_sub_le ((As - DirichletCharacter.LFunction ξ s) * Mo) (DP (U * V) (Pw ψ U V d) s)
    rw [hkey, norm_one] at this
    exact this
  have h2 : ‖(As - DirichletCharacter.LFunction ξ s) * Mo‖ ≤ E * U := by
    rw [norm_mul, norm_sub_rev]
    exact mul_le_mul hA hMo (norm_nonneg _) hE0
  linarith

end HoltzRH.ChoiceD


/-! ## Part G -/
namespace HoltzRH.ChoiceD
open Finset

lemma coef_bound (κ Cτ : ℝ) (hκ : 0 < κ)
    (hCτ : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ Cτ * (n : ℝ) ^ (κ / 8)) (k : ℕ) (hk : 1 ≤ k) :
    (k.divisors.card : ℝ) * (1 + Real.log k) * (k : ℝ) ^ (-(1 / 2 + κ)) ≤
      Cτ * (1 + 8 / κ) * (k : ℝ) ^ (-(1 / 2 + 3 * κ / 4)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpow1 : 1 ≤ (k : ℝ) ^ (κ / 8) := Real.one_le_rpow hk1 (by positivity)
  have hlog : 1 + Real.log k ≤ (1 + 8 / κ) * (k : ℝ) ^ (κ / 8) := by
    have h := Real.log_le_rpow_div hk0.le (show 0 < κ / 8 by positivity)
    have : (k : ℝ) ^ (κ / 8) / (κ / 8) = 8 / κ * (k : ℝ) ^ (κ / 8) := by
      field_simp
    rw [this] at h
    nlinarith
  have hlog0 : 0 ≤ 1 + Real.log k := by have := Real.log_nonneg hk1; linarith
  have e : (k : ℝ) ^ (κ / 8) * (k : ℝ) ^ (κ / 8) * (k : ℝ) ^ (-(1 / 2 + κ)) =
      (k : ℝ) ^ (-(1 / 2 + 3 * κ / 4)) := by
    rw [← Real.rpow_add hk0, ← Real.rpow_add hk0]; congr 1; ring
  calc (k.divisors.card : ℝ) * (1 + Real.log k) * (k : ℝ) ^ (-(1 / 2 + κ))
      ≤ (Cτ * (k : ℝ) ^ (κ / 8)) * ((1 + 8 / κ) * (k : ℝ) ^ (κ / 8)) *
          (k : ℝ) ^ (-(1 / 2 + κ)) := by
        have h1 := hCτ k hk
        have h0 : 0 ≤ Cτ * (k : ℝ) ^ (κ / 8) := le_trans (by positivity) h1
        gcongr
    _ = Cτ * (1 + 8 / κ) * ((k : ℝ) ^ (κ / 8) * (k : ℝ) ^ (κ / 8) * (k : ℝ) ^ (-(1 / 2 + κ))) := by
        ring
    _ = _ := by rw [e]

lemma a_bound (κ Cτ : ℝ) (hκ : 0 < κ)
    (hCτ : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ Cτ * (n : ℝ) ^ (κ / 8))
    (ψ : DirichletCharacter ℂ Q) (U V k : ℕ) (hk : 1 ≤ k) (w : ℂ)
    (hw : ‖w‖ ≤ 1 + Real.log k) (s : ℂ) (hs : 1 / 2 + κ ≤ s.re) :
    ‖cc ψ U V k * w * (k : ℂ) ^ (-s)‖ ≤ Cτ * (1 + 8 / κ) * (k : ℝ) ^ (-(1 / 2 + 3 * κ / 4)) := by
  rw [norm_mul, norm_mul]
  refine le_trans ?_ (coef_bound κ Cτ hκ hCτ k hk)
  gcongr
  · exact norm_cc_le ψ U V k hk
  · exact norm_cpow_le k hk s _ hs

lemma norm_neg_log_le (k : ℕ) (hk : 1 ≤ k) : ‖-Complex.log k‖ ≤ 1 + Real.log k := by
  rw [norm_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity), Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hk))]
  linarith

theorem main_bound (ρ : ℂ) (h₁ : 1 / 2 < ρ.re) (h₂ : ρ.re < 1) (CA : ℝ)
    (hCA : ∀ (d : ℕ) (hd : IsAdmissible d) (ψ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re →
      ∀ V : ℕ, 1 ≤ V →
        ‖(haveI : Fact d.Prime := ⟨hd.1⟩; haveI : NeZero d := ⟨hd.1.ne_zero⟩;
            DirichletCharacter.LFunction (GRHLean.quadTwist ψ d) s -
              ∑ n ∈ Icc 1 V, GRHLean.quadTwist ψ d (n : ZMod (Q * d)) * (n : ℂ) ^ (-s))‖
          ≤ CA * Real.sqrt d * Real.log d * (1 + ‖s‖ / s.re) * (V : ℝ) ^ (-s.re))
    (ε CH : ℝ) (hε : 0 < ε) (hHB : HBProp ε CH) (Cτ : ℝ) (hCτ0 : 0 ≤ Cτ)
    (hCτ : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ Cτ * (n : ℝ) ^ ((ρ.re - 1 / 2) / 8))
    (Z : ℝ) (hZ : 1 ≤ Z) (U V : ℕ) (hU : 1 ≤ U) (hUV : U ≤ V) (hXZ : ((U * V : ℕ) : ℝ) ≤ Z)
    (hsmall : |CA| * Real.sqrt (2 * Z) * Real.log (2 * Z) * (1 + (‖ρ‖ + 1) / ρ.re) *
      (V : ℝ) ^ (-ρ.re) * U ≤ 1 / 2) :
    ({d : ℕ | Z < d ∧ (d : ℝ) ≤ 2 * Z ∧ ∃ hd : IsAdmissible d,
        ∃ ψ : DirichletCharacter ℂ Q, ∃ s : ℂ, (s = ρ ∨ (s.im = 0 ∧ ρ.re ≤ s.re ∧ s.re ≤ 1)) ∧
          (haveI : Fact d.Prime := ⟨hd.1⟩; haveI : NeZero d := ⟨hd.1.ne_zero⟩;
            DirichletCharacter.LFunction (GRHLean.quadTwist ψ d) s) = 0}.ncard : ℝ)
      ≤ 16 * (Fintype.card (DirichletCharacter ℂ Q) : ℝ) * (|CH| * (2 * Z * Z) ^ ε * (3 * Z) *
          (4 * (Cτ * (1 + 8 / (ρ.re - 1 / 2))) ^ 2 * Tc (ρ.re - 1 / 2) ^ 3 *
            (U : ℝ) ^ (-((ρ.re - 1 / 2) / 2)))) := by
  classical
  set κ := ρ.re - 1 / 2 with hκdef
  have hκ : 0 < κ := by rw [hκdef]; linarith
  set β := ρ.re with hβdef
  have hβ0 : 0 < β := by linarith
  set X := U * V with hXdef
  set A := Cτ * (1 + 8 / κ) with hAdef
  have hA : 0 ≤ A := by positivity
  set B := |CH| * (2 * Z * Z) ^ ε * (3 * Z) * (4 * A ^ 2 * Tc κ ^ 3 * (U : ℝ) ^ (-(κ / 2)))
    with hBdef
  have hB0 : 0 ≤ B := by have := Tc_nonneg κ; positivity
  have hX1 : 1 ≤ X := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  set D : Finset ℕ := (Icc 1 ⌊2 * Z⌋₊ : Finset ℕ).filter
    (fun d : ℕ => Z < (d : ℝ) ∧ IsAdmissible d) with hDdef
  have hD : ∀ d ∈ D, d.Prime ∧ d % 8 = 7 ∧ Z < d ∧ (d : ℝ) ≤ 2 * Z := by
    intro d hd
    simp only [hDdef, mem_filter, mem_Icc] at hd
    obtain ⟨⟨-, hd2⟩, hZd, hp, hmod⟩ := hd
    refine ⟨hp, by simp only [Q] at hmod; omega, hZd, ?_⟩
    exact (Nat.le_floor_iff (by linarith)).1 hd2
  -- the large sieve bound at every point
  have hLS : ∀ (ψ : DirichletCharacter ℂ Q) (w : ℕ → ℂ),
      (∀ k, 1 ≤ k → ‖w k‖ ≤ 1 + Real.log k) → ∀ s : ℂ, 1 / 2 + κ ≤ s.re →
      ∑ d ∈ D, ‖∑ k ∈ Icc 1 X, (cc ψ U V k * w k * (k : ℂ) ^ (-s)) *
        ((jacobiSym k d : ℤ) : ℂ)‖ ^ 2 ≤ B := by
    intro ψ w hw s hs
    apply LS_bound κ ε CH hκ hε hHB Z A hZ hA U X hU hX1 hXZ _ _ _ D hD
    · intro k hk
      simp only [cc, if_pos hk, zero_mul]
    · intro k hk
      exact a_bound κ Cτ hκ hCτ ψ U V k (mem_Icc.1 hk).1 (w k) (hw k (mem_Icc.1 hk).1) s hs
  have hP : ∀ (ψ : DirichletCharacter ℂ Q) (s : ℂ), 1 / 2 + κ ≤ s.re →
      ∑ d ∈ D, ‖DP X (Pw ψ U V d) s‖ ^ 2 ≤ B := by
    intro ψ s hs
    refine le_trans (le_of_eq ?_) (hLS ψ (fun _ => 1) (fun k hk => by
      have := Real.log_nonneg (show (1 : ℝ) ≤ k by exact_mod_cast hk)
      simp only [norm_one]; linarith) s hs)
    refine sum_congr rfl fun d _ => ?_
    congr 2
    unfold DP Pw
    refine sum_congr rfl fun k _ => ?_
    beta_reduce
    ring
  have hP' : ∀ (ψ : DirichletCharacter ℂ Q) (t : ℝ), 1 / 2 + κ ≤ t →
      ∑ d ∈ D, ‖DP X (fun k => Pw ψ U V d k * -Complex.log k) t‖ ^ 2 ≤ B := by
    intro ψ t ht
    refine le_trans (le_of_eq ?_) (hLS ψ (fun k => -Complex.log k) (fun k hk =>
      norm_neg_log_le k hk) t (by simpa using ht))
    refine sum_congr rfl fun d _ => ?_
    congr 2
    unfold DP Pw
    refine sum_congr rfl fun k _ => ?_
    beta_reduce
    ring
  -- the per-`d` quantity
  set T : DirichletCharacter ℂ Q → ℕ → ℝ := fun ψ d =>
    ‖DP X (Pw ψ U V d) ρ‖ ^ 2 + ‖DP X (Pw ψ U V d) (β : ℂ)‖ ^ 2 +
      ∫ t in β..1, (‖DP X (Pw ψ U V d) t‖ ^ 2 +
        ‖DP X (fun k => Pw ψ U V d k * -Complex.log k) t‖ ^ 2) with hTdef
  have hcont : ∀ ψ d, Continuous (fun t : ℝ => ‖DP X (Pw ψ U V d) t‖ ^ 2 +
        ‖DP X (fun k => Pw ψ U V d k * -Complex.log k) t‖ ^ 2) := by
    intro ψ d
    have h1 := DP_continuous X (Pw ψ U V d)
    have h2 := DP_continuous X (fun k => Pw ψ U V d k * -Complex.log k)
    fun_prop
  have hint0 : ∀ ψ d, 0 ≤ ∫ t in β..1, (‖DP X (Pw ψ U V d) t‖ ^ 2 +
        ‖DP X (fun k => Pw ψ U V d k * -Complex.log k) t‖ ^ 2) := by
    intro ψ d
    apply intervalIntegral.integral_nonneg (by linarith)
    intro t _; positivity
  have hT0 : ∀ ψ d, 0 ≤ T ψ d := by
    intro ψ d
    have := hint0 ψ d
    simp only [hTdef]
    positivity
  have hTsum : ∀ ψ, ∑ d ∈ D, T ψ d ≤ 4 * B := by
    intro ψ
    simp only [hTdef, sum_add_distrib]
    have hρ := hP ψ ρ (by linarith)
    have hβ := hP ψ (β : ℂ) (by simp only [Complex.ofReal_re]; linarith)
    have hI : ∑ d ∈ D, ∫ t in β..1, (‖DP X (Pw ψ U V d) t‖ ^ 2 +
        ‖DP X (fun k => Pw ψ U V d k * -Complex.log k) t‖ ^ 2) ≤ 2 * B := by
      rw [← intervalIntegral.integral_finsetSum (fun d _ => (hcont ψ d).intervalIntegrable _ _)]
      have hc : Continuous (fun t : ℝ => ∑ d ∈ D, (‖DP X (Pw ψ U V d) t‖ ^ 2 +
          ‖DP X (fun k => Pw ψ U V d k * -Complex.log k) t‖ ^ 2)) :=
        continuous_finsetSum _ fun d _ => hcont ψ d
      calc ∫ t in β..1, ∑ d ∈ D, (‖DP X (Pw ψ U V d) t‖ ^ 2 +
            ‖DP X (fun k => Pw ψ U V d k * -Complex.log k) t‖ ^ 2)
          ≤ ∫ t in β..1, (2 * B) := by
            apply intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
              (continuous_const.intervalIntegrable _ _)
            intro t ht
            rw [sum_add_distrib]
            have h1 := hP ψ (t : ℂ) (by simp only [Complex.ofReal_re]; linarith [ht.1])
            have h2 := hP' ψ t (by linarith [ht.1])
            linarith
        _ = (1 - β) * (2 * B) := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ 2 * B := by
            have : 0 ≤ 2 * B := by positivity
            nlinarith
    linarith
  -- every bad `d` contributes at least `1/4`
  set S := {d : ℕ | Z < d ∧ (d : ℝ) ≤ 2 * Z ∧ ∃ hd : IsAdmissible d,
        ∃ ψ : DirichletCharacter ℂ Q, ∃ s : ℂ, (s = ρ ∨ (s.im = 0 ∧ ρ.re ≤ s.re ∧ s.re ≤ 1)) ∧
          (haveI : Fact d.Prime := ⟨hd.1⟩; haveI : NeZero d := ⟨hd.1.ne_zero⟩;
            DirichletCharacter.LFunction (GRHLean.quadTwist ψ d) s) = 0} with hSdef
  have hbad : ∀ d ∈ S, d ∈ D ∧ 1 / 4 ≤ ∑ ψ, T ψ d := by
    intro d hdS
    obtain ⟨hZd, hd2, hd, ψ, s, hs, hL⟩ := hdS
    have hdD : d ∈ D := by
      simp only [hDdef, mem_filter, mem_Icc]
      exact ⟨⟨hd.1.one_le, Nat.le_floor hd2⟩, hZd, hd⟩
    refine ⟨hdD, ?_⟩
    have : Fact d.Prime := ⟨hd.1⟩
    have : NeZero d := ⟨hd.1.ne_zero⟩
    have hsre : β ≤ s.re ∧ ‖s‖ ≤ ‖ρ‖ + 1 := by
      rcases hs with hsρ | ⟨him, hre1, hre2⟩
      · rw [hsρ]; exact ⟨le_rfl, by linarith⟩
      · refine ⟨hre1, ?_⟩
        have : s = (s.re : ℂ) := Complex.ext (by simp) (by simp [him])
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        linarith [norm_nonneg ρ]
    have hspos : 0 < s.re := by linarith [hsre.1]
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd.1.one_le
    have hV1 : 1 ≤ V := hU.trans hUV
    have hV1r : (1 : ℝ) ≤ V := by exact_mod_cast hV1
    set E := CA * Real.sqrt d * Real.log d * (1 + ‖s‖ / s.re) * (V : ℝ) ^ (-s.re) with hEdef
    have hA' := hCA d hd ψ s hspos V hV1
    have hEU : E * U ≤ 1 / 2 := by
      have hY0 : 0 ≤ Real.sqrt d * Real.log d * (1 + ‖s‖ / s.re) * (V : ℝ) ^ (-s.re) := by
        have := Real.log_nonneg hd1
        positivity
      have h1 : E ≤ |CA| * (Real.sqrt d * Real.log d * (1 + ‖s‖ / s.re) * (V : ℝ) ^ (-s.re)) := by
        rw [hEdef]
        calc CA * Real.sqrt d * Real.log d * (1 + ‖s‖ / s.re) * (V : ℝ) ^ (-s.re)
            = CA * (Real.sqrt d * Real.log d * (1 + ‖s‖ / s.re) * (V : ℝ) ^ (-s.re)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self CA) hY0
      have hsq : Real.sqrt d ≤ Real.sqrt (2 * Z) := Real.sqrt_le_sqrt hd2
      have hlg : Real.log d ≤ Real.log (2 * Z) := Real.log_le_log (by linarith) hd2
      have hfr : ‖s‖ / s.re ≤ (‖ρ‖ + 1) / β := by
        calc ‖s‖ / s.re ≤ (‖ρ‖ + 1) / s.re := by gcongr; exact hsre.2
          _ ≤ (‖ρ‖ + 1) / β := by gcongr; exact hsre.1
      have hVp : (V : ℝ) ^ (-s.re) ≤ (V : ℝ) ^ (-β) :=
        Real.rpow_le_rpow_of_exponent_le hV1r (by linarith [hsre.1])
      have h2 : Real.sqrt d * Real.log d * (1 + ‖s‖ / s.re) * (V : ℝ) ^ (-s.re) ≤
          Real.sqrt (2 * Z) * Real.log (2 * Z) * (1 + (‖ρ‖ + 1) / β) * (V : ℝ) ^ (-β) := by
        have := Real.log_nonneg hd1
        have : 0 ≤ Real.log (2 * Z) := Real.log_nonneg (by linarith)
        gcongr
      have hU0 : (0 : ℝ) ≤ U := by positivity
      calc E * U ≤ (|CA| * (Real.sqrt (2 * Z) * Real.log (2 * Z) * (1 + (‖ρ‖ + 1) / β) *
            (V : ℝ) ^ (-β))) * U := by
            gcongr
            exact h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
        _ = |CA| * Real.sqrt (2 * Z) * Real.log (2 * Z) * (1 + (‖ρ‖ + 1) / ρ.re) *
            (V : ℝ) ^ (-ρ.re) * U := by rw [hβdef]; ring
        _ ≤ 1 / 2 := hsmall
    have hP12 := zero_imp ψ d s hspos.le U V hU hUV E hA' hL hEU
    have hsq : 1 / 4 ≤ ‖DP X (Pw ψ U V d) s‖ ^ 2 := by nlinarith
    have hTψ : ‖DP X (Pw ψ U V d) s‖ ^ 2 ≤ T ψ d := by
      simp only [hTdef]
      rcases hs with hsρ | ⟨him, hre1, hre2⟩
      · rw [hsρ]
        have := hint0 ψ d
        nlinarith [sq_nonneg ‖DP X (Pw ψ U V d) (β : ℂ)‖]
      · have hseq : s = ((s.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
        have hg := gallagher (fun t : ℝ => DP X (Pw ψ U V d) t)
          (fun t : ℝ => DP X (fun k => Pw ψ U V d k * -Complex.log k) t)
          (fun t => DP_hasDerivAt X _ t) (DP_continuous X _) β 1 s.re hre1 hre2
        beta_reduce at hg
        rw [hseq]
        nlinarith [sq_nonneg ‖DP X (Pw ψ U V d) ρ‖]
    exact le_trans hsq (hTψ.trans (single_le_sum (fun ψ' _ => hT0 ψ' d) (mem_univ ψ)))
  -- counting
  set S' := D.filter (fun d => d ∈ S) with hS'def
  have hSS : S = ↑S' := by
    ext d
    constructor
    · intro h; exact Finset.mem_coe.2 (mem_filter.2 ⟨(hbad d h).1, h⟩)
    · intro h; exact (mem_filter.1 (Finset.mem_coe.1 h)).2
  have hcard : (S.ncard : ℝ) = S'.card := by rw [hSS, Set.ncard_coe_finset]
  rw [hcard]
  have hmain : (S'.card : ℝ) * (1 / 4) ≤ (Fintype.card (DirichletCharacter ℂ Q) : ℝ) * (4 * B) := by
    calc (S'.card : ℝ) * (1 / 4) = ∑ d ∈ S', (1 / 4 : ℝ) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ d ∈ S', ∑ ψ, T ψ d := by
          apply sum_le_sum
          intro d hd
          exact (hbad d (mem_filter.1 hd).2).2
      _ ≤ ∑ d ∈ D, ∑ ψ, T ψ d :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun d _ _ => sum_nonneg fun ψ _ => hT0 ψ d)
      _ = ∑ ψ, ∑ d ∈ D, T ψ d := sum_comm
      _ ≤ ∑ _ψ : DirichletCharacter ℂ Q, 4 * B := sum_le_sum fun ψ _ => hTsum ψ
      _ = (Fintype.card (DirichletCharacter ℂ Q) : ℝ) * (4 * B) := by
          rw [sum_const, nsmul_eq_mul, card_univ]
  linarith

end HoltzRH.ChoiceD


/-! ## Part H -/
namespace HoltzRH.ChoiceD
open Finset

lemma floor_half (x : ℝ) (hx : 1 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have h1 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have h2 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  linarith

/-- The shape of the imported child statement `twisted_L_approx`. -/
def TwProp (CA : ℝ) : Prop :=
  ∀ (d : ℕ) (hd : IsAdmissible d) (ψ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re →
      ∀ V : ℕ, 1 ≤ V →
        ‖(haveI : Fact d.Prime := ⟨hd.1⟩; haveI : NeZero d := ⟨hd.1.ne_zero⟩;
            DirichletCharacter.LFunction (GRHLean.quadTwist ψ d) s -
              ∑ n ∈ Icc 1 V, GRHLean.quadTwist ψ d (n : ZMod (Q * d)) * (n : ℂ) ^ (-s))‖
          ≤ CA * Real.sqrt d * Real.log d * (1 + ‖s‖ / s.re) * (V : ℝ) ^ (-s.re)

theorem choice_of_d_proof (hTw : ∃ CA : ℝ, TwProp CA)
    (hHBall : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, HBProp ε C)
    (ρ : ℂ) (h₁ : 1 / 2 < ρ.re) (h₂ : ρ.re < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∀ Z : ℝ, 1 ≤ Z →
      ({d : ℕ | Z < d ∧ (d : ℝ) ≤ 2 * Z ∧ ∃ hd : IsAdmissible d,
        ∃ ψ : DirichletCharacter ℂ Q, ∃ s : ℂ, (s = ρ ∨ (s.im = 0 ∧ ρ.re ≤ s.re ∧ s.re ≤ 1)) ∧
          (haveI : Fact d.Prime := ⟨hd.1⟩; haveI : NeZero d := ⟨hd.1.ne_zero⟩;
            DirichletCharacter.LFunction (GRHLean.quadTwist ψ d) s) = 0}.ncard : ℝ)
        ≤ C * Z ^ (1 - δ) := by
  obtain ⟨CA, hCA⟩ := hTw
  set κ := ρ.re - 1 / 2 with hκdef
  have hκ : 0 < κ := by rw [hκdef]; linarith
  have hβ0 : 0 < ρ.re := by linarith
  have hβκ : ρ.re = 1 / 2 + κ := by rw [hκdef]; ring
  set θ := κ / 4 with hθdef
  set ε := κ ^ 2 / 32 with hεdef
  set δ := κ ^ 2 / 16 with hδdef
  have hε : 0 < ε := by positivity
  have hδ : 0 < δ := by positivity
  obtain ⟨CH, hHB⟩ := hHBall ε hε
  obtain ⟨Cτ, hCτ0, hCτ⟩ := divisor_bound (κ / 8) (by positivity)
  set A := Cτ * (1 + 8 / κ) with hAdef
  set NQ : ℝ := (Fintype.card (DirichletCharacter ℂ Q) : ℝ)
  have hNQ : 0 ≤ NQ := by positivity
  set K₁ := |CH| * 2 ^ ε * 3 * (4 * A ^ 2 * Tc κ ^ 3) * 2 ^ (κ / 2) with hK₁def
  have hK₁ : 0 ≤ K₁ := by have := Tc_nonneg κ; positivity
  set K₂ := |CA| * (1 + (‖ρ‖ + 1) / ρ.re) * 64 / κ with hK₂def
  have hK₂ : 0 ≤ K₂ := by positivity
  -- parameters
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 - θ := by rw [hθdef]; linarith
  -- eventually small
  have hev : ∀ᶠ Z : ℝ in Filter.atTop, Z ^ (-(3 * κ / 8)) ≤ 1 / (2 * (K₂ + 1)) := by
    have := (tendsto_rpow_neg_atTop (show 0 < 3 * κ / 8 by positivity)).eventually
      (ge_mem_nhds (show (0 : ℝ) < 1 / (2 * (K₂ + 1)) by positivity))
    exact this
  obtain ⟨Z₀, hZ₀⟩ := Filter.eventually_atTop.1 hev
  set Z₁ := max Z₀ 1 with hZ₁def
  refine ⟨δ, hδ, max (16 * NQ * K₁) (2 * Z₁ ^ δ), fun Z hZ => ?_⟩
  have hZ0 : 0 < Z := by linarith
  set S := {d : ℕ | Z < d ∧ (d : ℝ) ≤ 2 * Z ∧ ∃ hd : IsAdmissible d,
        ∃ ψ : DirichletCharacter ℂ Q, ∃ s : ℂ, (s = ρ ∨ (s.im = 0 ∧ ρ.re ≤ s.re ∧ s.re ≤ 1)) ∧
          (haveI : Fact d.Prime := ⟨hd.1⟩; haveI : NeZero d := ⟨hd.1.ne_zero⟩;
            DirichletCharacter.LFunction (GRHLean.quadTwist ψ d) s) = 0} with hSdef
  have hZpow : 0 ≤ Z ^ (1 - δ) := by positivity
  by_cases hbig : Z₁ ≤ Z
  · -- large `Z`
    have hZθ : 1 ≤ Z ^ θ := Real.one_le_rpow hZ hθ0.le
    have hZθ' : 1 ≤ Z ^ (1 - θ) := Real.one_le_rpow hZ (by linarith)
    set U := ⌊Z ^ θ⌋₊ with hUdef
    set V := ⌊Z ^ (1 - θ)⌋₊ with hVdef
    have hU : 1 ≤ U := Nat.le_floor (by exact_mod_cast hZθ)
    have hUV : U ≤ V := Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hZ hθ1)
    have hUle : (U : ℝ) ≤ Z ^ θ := Nat.floor_le (by positivity)
    have hVle : (V : ℝ) ≤ Z ^ (1 - θ) := Nat.floor_le (by positivity)
    have hUge : Z ^ θ / 2 ≤ U := floor_half _ hZθ
    have hVge : Z ^ (1 - θ) / 2 ≤ V := floor_half _ hZθ'
    have hXZ : ((U * V : ℕ) : ℝ) ≤ Z := by
      push_cast
      calc (U : ℝ) * V ≤ Z ^ θ * Z ^ (1 - θ) := by gcongr
        _ = Z := by rw [← Real.rpow_add hZ0]; simp
    -- smallness of the approximation error
    have hsmall : |CA| * Real.sqrt (2 * Z) * Real.log (2 * Z) * (1 + (‖ρ‖ + 1) / ρ.re) *
        (V : ℝ) ^ (-ρ.re) * U ≤ 1 / 2 := by
      have hs1 : Real.sqrt (2 * Z) ≤ 2 * Z ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow Z]
        gcongr
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
      have hs2 : Real.log (2 * Z) ≤ 16 / κ * Z ^ (κ / 8) := by
        have h := Real.log_le_rpow_div (show (0 : ℝ) ≤ 2 * Z by linarith)
          (show 0 < κ / 8 by positivity)
        rw [Real.mul_rpow (by norm_num) hZ0.le] at h
        have h2 : (2 : ℝ) ^ (κ / 8) ≤ 2 := by
          calc (2 : ℝ) ^ (κ / 8) ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 2 := Real.rpow_one 2
        have h3 : 2 ^ (κ / 8) * Z ^ (κ / 8) / (κ / 8) ≤ 16 / κ * Z ^ (κ / 8) := by
          rw [div_le_iff₀ (by positivity)]
          have : 0 ≤ Z ^ (κ / 8) := by positivity
          calc 2 ^ (κ / 8) * Z ^ (κ / 8) ≤ 2 * Z ^ (κ / 8) := by gcongr
            _ = 16 / κ * Z ^ (κ / 8) * (κ / 8) := by
                have hk : 16 / κ * (κ / 8) = 2 := by field_simp; try ring
                rw [mul_right_comm, hk]
        linarith
      have hs3 : (V : ℝ) ^ (-ρ.re) ≤ 2 * Z ^ ((1 - θ) * (-ρ.re)) := by
        have hpos : 0 < Z ^ (1 - θ) / 2 := by positivity
        calc (V : ℝ) ^ (-ρ.re) ≤ (Z ^ (1 - θ) / 2) ^ (-ρ.re) :=
              Real.rpow_le_rpow_of_nonpos hpos hVge (by linarith)
          _ = Z ^ ((1 - θ) * (-ρ.re)) * 2 ^ ρ.re := by
              rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hZ0.le,
                Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
          _ ≤ Z ^ ((1 - θ) * (-ρ.re)) * 2 := by
              gcongr
              calc (2 : ℝ) ^ ρ.re ≤ 2 ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
                _ = 2 := Real.rpow_one 2
          _ = 2 * Z ^ ((1 - θ) * (-ρ.re)) := by ring
      have hlog0 : 0 ≤ Real.log (2 * Z) := Real.log_nonneg (by linarith)
      have hexp : 1 / 2 + κ / 8 + (1 - θ) * (-ρ.re) + θ ≤ -(3 * κ / 8) := by
        have hκh : κ < 1 / 2 := by rw [hκdef]; linarith
        rw [hθdef, hβκ]; nlinarith [mul_pos hκ (sub_pos.2 hκh)]
      calc |CA| * Real.sqrt (2 * Z) * Real.log (2 * Z) * (1 + (‖ρ‖ + 1) / ρ.re) *
            (V : ℝ) ^ (-ρ.re) * U
          ≤ |CA| * (2 * Z ^ (1 / 2 : ℝ)) * (16 / κ * Z ^ (κ / 8)) * (1 + (‖ρ‖ + 1) / ρ.re) *
            (2 * Z ^ ((1 - θ) * (-ρ.re))) * Z ^ θ := by
            gcongr
        _ = K₂ * (Z ^ (1 / 2 : ℝ) * Z ^ (κ / 8) * Z ^ ((1 - θ) * (-ρ.re)) * Z ^ θ) := by
            rw [hK₂def]; ring
        _ = K₂ * Z ^ (1 / 2 + κ / 8 + (1 - θ) * (-ρ.re) + θ) := by
            rw [Real.rpow_add hZ0, Real.rpow_add hZ0, Real.rpow_add hZ0]
        _ ≤ K₂ * Z ^ (-(3 * κ / 8)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ hexp) hK₂
        _ ≤ K₂ * (1 / (2 * (K₂ + 1))) := by
            gcongr
            exact hZ₀ Z (le_trans (le_max_left _ _) hbig)
        _ ≤ 1 / 2 := by
            rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
    have hmain := main_bound ρ h₁ h₂ CA hCA ε CH hε hHB Cτ hCτ0 hCτ Z hZ U V hU hUV hXZ hsmall
    -- bound for `B`
    have hUpow : (U : ℝ) ^ (-(κ / 2)) ≤ 2 ^ (κ / 2) * Z ^ (-(θ * (κ / 2))) := by
      have hpos : 0 < Z ^ θ / 2 := by positivity
      calc (U : ℝ) ^ (-(κ / 2)) ≤ (Z ^ θ / 2) ^ (-(κ / 2)) :=
            Real.rpow_le_rpow_of_nonpos hpos hUge (by linarith)
        _ = 2 ^ (κ / 2) * Z ^ (-(θ * (κ / 2))) := by
            rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hZ0.le,
              Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
            ring_nf
    have hB : |CH| * (2 * Z * Z) ^ ε * (3 * Z) *
        (4 * (Cτ * (1 + 8 / (ρ.re - 1 / 2))) ^ 2 * Tc (ρ.re - 1 / 2) ^ 3 *
          (U : ℝ) ^ (-((ρ.re - 1 / 2) / 2))) ≤ K₁ * Z ^ (1 - δ) := by
      rw [← hκdef, ← hAdef]
      have hT := Tc_nonneg κ
      calc |CH| * (2 * Z * Z) ^ ε * (3 * Z) * (4 * A ^ 2 * Tc κ ^ 3 * (U : ℝ) ^ (-(κ / 2)))
          ≤ |CH| * (2 * Z * Z) ^ ε * (3 * Z) *
              (4 * A ^ 2 * Tc κ ^ 3 * (2 ^ (κ / 2) * Z ^ (-(θ * (κ / 2))))) := by
            gcongr
        _ = K₁ * (Z ^ ε * Z ^ ε * Z * Z ^ (-(θ * (κ / 2)))) := by
            rw [Real.mul_rpow (by positivity) hZ0.le, Real.mul_rpow (by norm_num) hZ0.le, hK₁def]
            ring
        _ = K₁ * Z ^ (1 - δ) := by
            congr 1
            rw [show Z ^ ε * Z ^ ε * Z * Z ^ (-(θ * (κ / 2))) =
                Z ^ (ε + ε + 1 + -(θ * (κ / 2))) by
              rw [Real.rpow_add hZ0, Real.rpow_add hZ0, Real.rpow_add hZ0, Real.rpow_one]]
            congr 1
            rw [hεdef, hδdef, hθdef]; ring
    calc (S.ncard : ℝ) ≤ 16 * NQ * (|CH| * (2 * Z * Z) ^ ε * (3 * Z) *
          (4 * (Cτ * (1 + 8 / (ρ.re - 1 / 2))) ^ 2 * Tc (ρ.re - 1 / 2) ^ 3 *
            (U : ℝ) ^ (-((ρ.re - 1 / 2) / 2)))) := hmain
      _ ≤ 16 * NQ * (K₁ * Z ^ (1 - δ)) := by gcongr
      _ = (16 * NQ * K₁) * Z ^ (1 - δ) := by ring
      _ ≤ max (16 * NQ * K₁) (2 * Z₁ ^ δ) * Z ^ (1 - δ) := by
          gcongr; exact le_max_left _ _
  · -- small `Z`: trivial bound
    push Not at hbig
    have hsub : S ⊆ ↑(Icc 1 ⌊2 * Z⌋₊) := by
      intro d hd
      obtain ⟨hZd, hd2, hdA, -⟩ := hd
      simp only [coe_Icc, Set.mem_Icc]
      exact ⟨hdA.1.one_le, Nat.le_floor hd2⟩
    have h1 : (S.ncard : ℝ) ≤ 2 * Z := by
      have := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      have hc : (Icc 1 ⌊2 * Z⌋₊).card = ⌊2 * Z⌋₊ := by simp
      rw [Set.ncard_coe_finset, hc] at this
      have h2 : ((⌊2 * Z⌋₊ : ℕ) : ℝ) ≤ 2 * Z := Nat.floor_le (by linarith)
      exact le_trans (by exact_mod_cast this) h2
    have h2 : 2 * Z ≤ 2 * Z₁ ^ δ * Z ^ (1 - δ) := by
      have e : Z = Z ^ δ * Z ^ (1 - δ) := by
        rw [← Real.rpow_add hZ0]; simp
      have h3 : Z ^ δ ≤ Z₁ ^ δ := Real.rpow_le_rpow hZ0.le hbig.le hδ.le
      calc 2 * Z = 2 * (Z ^ δ * Z ^ (1 - δ)) := by rw [← e]
        _ ≤ 2 * (Z₁ ^ δ * Z ^ (1 - δ)) := by gcongr
        _ = 2 * Z₁ ^ δ * Z ^ (1 - δ) := by ring
    calc (S.ncard : ℝ) ≤ 2 * Z₁ ^ δ * Z ^ (1 - δ) := h1.trans h2
      _ ≤ max (16 * NQ * K₁) (2 * Z₁ ^ δ) * Z ^ (1 - δ) := by
          gcongr; exact le_max_right _ _

end HoltzRH.ChoiceD


open HoltzRH in
theorem solution (ρ : ℂ) (h₁ : 1 / 2 < ρ.re) (h₂ : ρ.re < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∀ Z : ℝ, 1 ≤ Z →
      ({d : ℕ | Z < d ∧ (d : ℝ) ≤ 2 * Z ∧ ∃ hd : IsAdmissible d,
        ∃ ψ : DirichletCharacter ℂ Q, ∃ s : ℂ, (s = ρ ∨ (s.im = 0 ∧ ρ.re ≤ s.re ∧ s.re ≤ 1)) ∧
          (haveI : Fact d.Prime := ⟨hd.1⟩; haveI : NeZero d := ⟨hd.1.ne_zero⟩;
            DirichletCharacter.LFunction (GRHLean.quadTwist ψ d) s) = 0}.ncard : ℝ)
        ≤ C * Z ^ (1 - δ) :=
  HoltzRH.ChoiceD.choice_of_d_proof HoltzRH.twisted_L_approx
    (fun ε hε => HoltzRH.heath_brown_large_sieve ε hε) ρ h₁ h₂
