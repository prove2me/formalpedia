-- Prove2me | solution 1 for syracuse_affine_certificate_complete_for_strict_descent
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T19:22:16.496698+00:00
-- url     : https://prove2.me/submissions/44d01e11-6963-4cc1-82df-4cb882194ef4

import Definitions.hex_b6.hex_ea.Def_syracuseAffineCertificate
import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring
import Theorems.hex_35.hex_f7.Thm_syracuse_descent_of_affine_certificate

private def descentBudget : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, n => (3*n+1).factorization 2 + descentBudget t (syracuseStep n)

private theorem oneStepNumerator (n : ℕ) :
    2 ^ (3*n+1).factorization 2 * syracuseStep n = 3*n+1 :=
  Nat.ordProj_mul_ordCompl_eq_self (3*n+1) 2

private theorem oddAfterStep (n : ℕ) : Odd (syracuseStep n) :=
  Nat.not_even_iff_odd.mp fun h =>
    Nat.not_dvd_ordCompl Nat.prime_two (by omega : 3*n+1 ≠ 0) h.two_dvd

private theorem steps_le_budget (t n : ℕ) (hn : Odd n) : t ≤ descentBudget t n := by
  induction t generalizing n with
  | zero => simp [descentBudget]
  | succ t ih =>
    have htwo : 2 ∣ 3*n+1 := by
      obtain ⟨q,hq⟩ := hn
      exact ⟨3*q+2,by omega⟩
    have hvalue := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two
      (by omega : 3*n+1 ≠ 0)).mp htwo
    have htail := ih (syracuseStep n) (oddAfterStep n)
    simp only [descentBudget]
    omega

private theorem orbitNumeratorLowerBound (t n : ℕ) :
    3^t*n ≤ 2^(descentBudget t n)*syracuseStep^[t] n := by
  induction t generalizing n with
  | zero => simp [descentBudget]
  | succ t ih =>
    let a := (3*n+1).factorization 2
    calc
      3^(t+1)*n = 3^t*(3*n) := by rw [pow_succ, Nat.mul_assoc]
      _ ≤ 3^t*(3*n+1) := Nat.mul_le_mul_left _ (by omega)
      _ = 3^t*(2^a*syracuseStep n) := by rw [oneStepNumerator]
      _ = 2^a*(3^t*syracuseStep n) := by ac_rfl
      _ ≤ 2^a*(2^(descentBudget t (syracuseStep n))*syracuseStep^[t] (syracuseStep n)) :=
        Nat.mul_le_mul_left _ (ih (syracuseStep n))
      _ = _ := by simp only [a, descentBudget, pow_add, Function.iterate_succ_apply, Nat.mul_assoc]

private theorem precisionForDescent (t n : ℕ) (hodd : Odd n)
    (drop : syracuseStep^[t] n < n) :
    ∃ K : ℕ, t ≤ K+1 ∧ descentBudget t n < K ∧ n < 2^K ∧
      3^t * 2^(K-descentBudget t n) ≤ 2^K := by
  let budget := descentBudget t n
  let K := max budget n.log2 + 1
  have hn : 0 < n := by omega
  have hp : 0 < (2 : ℕ)^budget := Nat.pow_pos (by decide)
  have htotal : 3^t*n < 2^budget*n :=
    (orbitNumeratorLowerBound t n).trans_lt (Nat.mul_lt_mul_of_pos_left drop hp)
  have hcoeff : 3^t ≤ 2^budget := Nat.le_of_mul_le_mul_right htotal.le hn
  have ht := steps_le_budget t n hodd
  have hsize : n < 2^K :=
    (Nat.log2_lt hn.ne').mp (Nat.lt_succ_of_le (le_max_right budget n.log2))
  refine ⟨K, by dsimp [K,budget]; omega, by dsimp [K,budget]; omega, hsize, ?_⟩
  change 3^t * 2^(K-budget) ≤ 2^K
  calc
    _ ≤ 2^budget * 2^(K-budget) := Nat.mul_le_mul_right _ hcoeff
    _ = _ := by rw [← pow_add]; congr 1; dsimp [K]; omega

private theorem valuation_gcd_two_pow (A K : ℕ) (hA : A≠0)
    (hK : A.factorization 2≤K) : A.gcd (2^K) = 2^(A.factorization 2) := by
  have hdA : 2^(A.factorization 2) ∣ A :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hA).mpr le_rfl
  have hdK : 2^(A.factorization 2) ∣ 2^K := pow_dvd_pow 2 hK
  obtain ⟨j, _, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_right A (2^K))
  have hdJ : 2^j∣A := by rw [←he]; exact Nat.gcd_dvd_left A (2^K)
  apply Nat.dvd_antisymm _ (Nat.dvd_gcd hdA hdK)
  rw [he]
  exact pow_dvd_pow 2 ((Nat.prime_two.pow_dvd_iff_le_factorization hA).mp hdJ)

private theorem affineSearch_complete (t fuel r K x u bits : ℕ)
    (ht : 0<t) (hfuel : t≤fuel) (hbits : bits≤K)
    (hbudget : descentBudget t x<bits)
    (hsl : 3^t*u*2^(bits-descentBudget t x)≤2^K)
    (hdesc : syracuseStep^[t] x<r) :
    syracuseAffineCertSearch r (2^K) fuel x (u*2^bits)=true := by
  induction t generalizing fuel x u bits with
  | zero => omega
  | succ t it =>
    rcases fuel with _ | fuel
    · omega
    let A := 3*x+1
    let S := 3*(u*2^bits)
    let e := A.factorization 2
    have hA : A≠0 := by dsimp [A]; omega
    change e + descentBudget t (syracuseStep x)<bits at hbudget
    have ed : e≤bits := by omega
    have hG : A.gcd (2^K) = 2^e := valuation_gcd_two_pow A K hA (ed.trans hbits)
    have hGuard : (2*2^e)∣S := by
      have he1 : e+1≤bits := by omega
      have hd := pow_dvd_pow 2 he1
      rw [pow_succ, Nat.mul_comm (2^e) 2] at hd
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd u) 3
    have hgD : 2^e∣S := by
      exact (dvd_mul_left (2^e) 2).trans hGuard
    have hgLoose : Nat.gcd (Nat.gcd A S) (2^K) = 2^e := by
      rw [Nat.gcd_assoc,Nat.gcd_comm S (2^K),← Nat.gcd_assoc,hG,Nat.gcd_eq_left hgD]
    have hquot : S / 2^e = (3*u)*2^(bits-e) := by
      have hmul : S = ((3*u)*2^(bits-e))*2^e := by
        calc
          S = (3*u)*2^bits := by dsimp [S]; ring
          _ = (3*u)*(2^(bits-e)*2^e) := by rw [←pow_add,Nat.sub_add_cancel ed]
          _ = _ := by ring
      rw [hmul,Nat.mul_div_cancel _ (Nat.two_pow_pos e)]
    have hoff : A / 2^e = syracuseStep x := rfl
    have hodd : syracuseStep x % 2 = 1 := by
      have hd : ¬ 2∣syracuseStep x := Nat.not_dvd_ordCompl Nat.prime_two hA
      omega
    have hsd : syracuseStep^[t] (syracuseStep x)<r := by
      rw [Function.iterate_succ_apply] at hdesc
      exact hdesc
    cases t with
    | zero =>
      have hsl0 : (3*u)*2^(bits-e)≤2^K := by
        simpa [descentBudget,A,e] using hsl
      have hd0 : syracuseStep x<r := by simpa using hsd
      rw [syracuseAffineCertSearch]
      change ((decide (A / (Nat.gcd (Nat.gcd A S) (2^K)) < r) &&
        decide (S / (Nat.gcd (Nat.gcd A S) (2^K)) ≤ 2^K)) || _) = true
      rw [hgLoose,hoff,hquot,decide_eq_true hd0,decide_eq_true hsl0]
      rfl
    | succ t =>
      have hsl0 : 3^(t+1)*(3*u)*2^(bits-e-descentBudget (t+1) (syracuseStep x))≤2^K := by
        have hdiff : bits-e-descentBudget (t+1) (syracuseStep x) =
            bits-descentBudget (t+2) x := by
          change bits-e-descentBudget (t+1) (syracuseStep x) =
            bits-(e+descentBudget (t+1) (syracuseStep x))
          omega
        rw [hdiff,←Nat.mul_assoc (3^(t+1)) 3 u, ←pow_succ]
        exact hsl
      have hrec := it fuel (syracuseStep x) (3*u) (bits-e) (by omega) (by omega) (by omega)
        (by omega) hsl0 hsd
      rw [syracuseAffineCertSearch]
      change (_ || (((S % (2*Nat.gcd A (2^K))) == 0) &&
        (A / (Nat.gcd A (2^K)) % 2 == 1) &&
        syracuseAffineCertSearch r (2^K) fuel
          (A / (Nat.gcd A (2^K))) (S / (Nat.gcd A (2^K))))) = true
      rw [hG,hoff,hquot,hodd,Nat.mod_eq_zero_of_dvd hGuard,hrec]
      simp

theorem solution (n : ℕ) (hodd : Odd n) :
    (∃ t : ℕ, syracuseStep^[t] n < n) ↔
      ∃ K : ℕ, syracuseAffineCertificate K (n % 2^K) = true := by
  constructor
  · rintro ⟨t,ht⟩
    have hpos : 0 < t := by
      by_contra! ht0
      have : t = 0 := by omega
      subst t
      simp at ht
    obtain ⟨K,hfuel,hbudget,hsize,hcoeff⟩ := precisionForDescent t n hodd ht
    refine ⟨K,?_⟩
    rw [Nat.mod_eq_of_lt hsize, syracuseAffineCertificate]
    rw [Bool.and_eq_true]
    refine ⟨by simp [Nat.odd_iff.mp hodd], ?_⟩
    have hsl : 3^t*1*2^(K-descentBudget t n) ≤ 2^K := by simpa using hcoeff
    simpa using affineSearch_complete t (K+1) n K n 1 K hpos hfuel le_rfl hbudget hsl ht
  · rintro ⟨K,hcert⟩
    exact syracuse_descent_of_affine_certificate K n hcert
