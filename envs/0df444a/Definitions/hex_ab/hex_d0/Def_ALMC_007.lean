-- Prove2me | Definitions.hex_ab.hex_d0.Def_ALMC_007
-- name    : ALMC_007
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:34:19.641646+00:00
-- url     : https://prove2.me/theorems/abd0da90-083a-56d1-b89b-9b0c88c83ef0
-- title:
--   Almost-linear modular composition library, part 007
-- statement:
--   Part `ALMC_007` of the formal library behind the uniform almost-linear modular-composition circuits (Zhou--Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings, Theorem 1.1): the authors' division-free arithmetic and almost-linear modular-composition Lean developments (ported to this Mathlib), flat platform circuits, postfix circuit programs and their polynomial-time generation, and computable mirrors of the circuit builders. It contains the modules `Solutions.DF.Fourier.CyclicInput`, `Solutions.DF.Fourier.CyclicFullProduct`, `Solutions.DF.Polynomial.PrimePowerFullMultiplication`, `Solutions.DF.Polynomial.FullProductResources`, `Solutions.DF.Polynomial.TernaryFullMultiplication`, `Solutions.DF.Polynomial.FastMultiplication`, `Solutions.DF.Polynomial.CantorFullBounds`, `Solutions.DF.Polynomial.TruncatedMultiplication`, `Solutions.DF.Polynomial.CantorMultiplication`, `Solutions.DF.Circuit.TruncatedLift`, `Solutions.DF.Circuit.TruncatedLiftCorrectness`, `Solutions.DF.Polynomial.NewtonStep`, `Solutions.DF.Polynomial.MonicQuotient`, `Solutions.DF.Polynomial.MonicRemainder`, `Solutions.DF.Polynomial.NewtonInverse`, `Solutions.DF.Polynomial.SeriesInverse`, `Solutions.DF.Polynomial.MonicReduction`, `Solutions.DF.Polynomial.QuotientMultiplication`, `Solutions.DF.Polynomial.CantorNewtonCost`, `Solutions.DF.Circuit.TruncatedLiftResources`, `Solutions.DF.Polynomial.CantorNewtonResources`, `Solutions.DF.Polynomial.MonicPreparedLinear`, `Solutions.M.DFMul` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ALMC_002`, `Definitions.Def_ALMC_008`, `Definitions.Def_ALMC_009`, `Definitions.Def_ALMC_011`, `Definitions.Def_ALMC_013`, `Definitions.Def_ALMC_014`, `Definitions.Def_ALMC_016`.
-- source:
--   Y. Zhou and M. Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings (Theorem 1.1); authors' Lean repositories almost-linear-modular-composition-lean and division-free-arithmetic-lean (Apache-2.0); modules listed in the description

import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic
import Definitions.hex_3b.hex_a6.Def_ALMC_002
import Definitions.hex_71.hex_a7.Def_ALMC_008
import Definitions.hex_2e.hex_c1.Def_ALMC_009
import Definitions.hex_43.hex_a9.Def_ALMC_011
import Definitions.hex_f4.hex_9f.Def_ALMC_013
import Definitions.hex_94.hex_99.Def_ALMC_014
import Definitions.hex_80.hex_2c.Def_ALMC_016

section
namespace DivisionFree.Fourier
open DivisionFree
noncomputable def cyclicInput (n m : ℕ) [NeZero m] :
    Circuit (Bool × Fin n) (Bool × ZMod m) :=
  .comp
    (.bundle fun o : Bool × ZMod m =>
      if h : o.2.val < n then
        .wire fun _ : PUnit => (o.1, ⟨o.2.val, h⟩)
      else .zero)
    (.wire fun o : Bool × ZMod m => (o, PUnit.unit))
@[simp] theorem cyclicInput_eval {R : Type*} [Ring R] {n m : ℕ} [NeZero m]
    (x : Bool × Fin n → R) (b : Bool) (j : ZMod m) :
    (cyclicInput n m).eval x (b, j) =
      if h : j.val < n then x (b, ⟨j.val, h⟩) else 0 := by
  by_cases h : j.val < n <;> simp [cyclicInput, h]
theorem cyclicInput_cost (n m : ℕ) [NeZero m] :
    (cyclicInput n m).cost = 0 := by
  classical
  simp only [cyclicInput, Circuit.comp_cost, Circuit.bundle_cost, Circuit.wire_cost]
  apply Finset.sum_eq_zero
  intro o ho
  split_ifs <;> simp
theorem cyclicInput_multiplications (n m : ℕ) [NeZero m] :
    (cyclicInput n m).multiplications = 0 := by
  classical
  simp only [cyclicInput, Circuit.comp_multiplications,
    Circuit.bundle_multiplications, Circuit.wire_multiplications]
  apply Finset.sum_eq_zero
  intro o ho
  split_ifs <;> simp
theorem cyclicInput_constantBits (n m : ℕ) [NeZero m] :
    (cyclicInput n m).constantBits = 0 := by
  classical
  simp only [cyclicInput, Circuit.comp_constantBits, Circuit.constantBits]
  apply Finset.sum_eq_zero
  intro o ho
  split_ifs <;> simp [Circuit.constantBits]
theorem cyclicInput_toPolynomial {R : Type*} [CommRing R]
    (n m : ℕ) [NeZero m] (hnm : n ≤ m)
    (x : Bool × Fin n → R) (b : Bool) :
    toPolynomial (fun j => (cyclicInput n m).eval x (b, j)) =
      PolynomialArithmetic.vectorPolynomial n (fun i => x (b, i)) := by
  classical
  let p := PolynomialArithmetic.vectorPolynomial n (fun i => x (b, i))
  have hcoeff (j : ZMod m) :
      (cyclicInput n m).eval x (b, j) = p.coeff j.val := by
    rw [cyclicInput_eval (R := R)]
    by_cases h : j.val < n
    · simp [p, h, PolynomialArithmetic.vectorPolynomial_coeff_of_lt n j.val _ h]
    · simp [p, h, PolynomialArithmetic.vectorPolynomial_coeff_eq_zero_of_ge n j.val _ (by omega)]
  have hfun : (fun j : ZMod m => (cyclicInput n m).eval x (b, j)) =
      fun j => p.coeff j.val := funext hcoeff
  rw [hfun]
  apply toPolynomial_coefficients p
  intro k hk
  dsimp [p]
  exact PolynomialArithmetic.vectorPolynomial_coeff_eq_zero_of_ge n k _ (by omega)
end DivisionFree.Fourier
end
section
namespace DivisionFree.Fourier
open PolynomialArithmetic
noncomputable def cyclicFullProduct (n m : ℕ) [NeZero m]
    (P : Circuit (Bool × ZMod m) (ZMod m)) (N : Circuit (ZMod m) (ZMod m)) :
    Circuit (Bool × Fin n) (Fin (2 * n)) :=
  .comp (cyclicInput n m)
    (.comp P (.comp N (.wire fun k : Fin (2 * n) => (k.val : ZMod m))))
theorem cyclicFullProduct_cost (n m : ℕ) [NeZero m]
    (P : Circuit (Bool × ZMod m) (ZMod m)) (N : Circuit (ZMod m) (ZMod m)) :
    (cyclicFullProduct n m P N).cost = P.cost + N.cost := by
  simp [cyclicFullProduct, cyclicInput_cost]
theorem cyclicFullProduct_correct {R : Type*} [CommRing R]
    (n m D : ℕ) [NeZero m] (hlen : 2 * n ≤ D) (hD : D ≤ m)
    (hdegree : (Polynomial.cyclotomic m R).degree = (D : WithBot ℕ))
    (d : ℕ) (P : Circuit (Bool × ZMod m) (ZMod m)) (N : Circuit (ZMod m) (ZMod m))
    (hP : ∀ y : Bool × ZMod m → R, toCyclotomic (P.eval y) = (d : CyclotomicRing R m) *
      (toCyclotomic (fun j => y (false, j)) * toCyclotomic (fun j => y (true, j))))
    (hN : ∀ y : ZMod m → R, toCyclotomic (N.eval y) = toCyclotomic y)
    (htail : ∀ (y : ZMod m → R) (j : ZMod m), D ≤ j.val → N.eval y j = 0)
    (x : Bool × Fin n → R) :
    vectorPolynomial (2 * n) ((cyclicFullProduct n m P N).eval x) =
      Polynomial.C (d : R) * (vectorPolynomial n (fun i => x (false, i)) *
        vectorPolynomial n (fun i => x (true, i))) := by
  let y := (cyclicInput n m).eval x
  let z := N.eval (P.eval y)
  let q := Polynomial.C (d : R) * (vectorPolynomial n (fun i => x (false, i)) *
    vectorPolynomial n (fun i => x (true, i)))
  have hq (k : ℕ) (hk : 2 * n ≤ k) : q.coeff k = 0 := by
    dsimp [q]
    rw [Polynomial.coeff_C_mul,
      vectorPolynomial_mul_coeff_eq_zero_of_ge n k _ _ (by omega), mul_zero]
  have hz (k : ℕ) (hk : D ≤ k) : (toPolynomial z).coeff k = 0 := by
    by_cases hkm : k < m
    · have hval : (k : ZMod m).val = k := ZMod.val_natCast_of_lt hkm
      have hc := toPolynomial_coeff z (k : ZMod m)
      rw [hval] at hc
      rw [hc]
      exact htail (P.eval y) (k : ZMod m) (by simpa only [hval] using hk)
    · exact toPolynomial_coeff_zero z k (by omega)
  have hclass : AdjoinRoot.mk (Polynomial.cyclotomic m R) (toPolynomial z) =
      AdjoinRoot.mk (Polynomial.cyclotomic m R) q := by
    rw [← toCyclotomic_eq_mk]
    change toCyclotomic (N.eval (P.eval y)) = _
    rw [hN, hP, toCyclotomic_eq_mk, toCyclotomic_eq_mk]
    dsimp [y, q]
    rw [cyclicInput_toPolynomial n m (by omega) x false,
      cyclicInput_toPolynomial n m (by omega) x true]
    simp only [map_mul, map_natCast]
  have hpoly : toPolynomial z = q := by
    apply eq_of_mk_eq_of_degree_lt (Polynomial.cyclotomic m R) (Polynomial.cyclotomic.monic m R)
    · rw [hdegree]
      exact (Polynomial.degree_lt_iff_coeff_zero _ D).mpr hz
    · rw [hdegree]
      exact (Polynomial.degree_lt_iff_coeff_zero _ D).mpr (fun k hk => hq k (by omega))
    · exact hclass
  apply Polynomial.ext
  intro k
  by_cases hk : k < 2 * n
  · rw [vectorPolynomial_coeff_of_lt (2 * n) k _ hk]
    simp only [cyclicFullProduct, Circuit.eval_comp, Circuit.eval_wire]
    change z (k : ZMod m) = q.coeff k
    have hc := congrArg (fun a : Polynomial R => a.coeff (k : ZMod m).val) hpoly
    rw [toPolynomial_coeff, ZMod.val_natCast_of_lt (show k < m by omega)] at hc
    exact hc
  · rw [vectorPolynomial_coeff_eq_zero_of_ge (2 * n) k _ (by omega)]
    exact (hq k (by omega)).symm
end DivisionFree.Fourier
end
section
namespace DivisionFree.PolynomialArithmetic
open Fourier
universe u
noncomputable def primePowerFullMultiplier (p n : ℕ) [NeZero p]
    (hp : p.Prime) (hn : 1 ≤ n) :
    ScaledFullMultiplier n ((p : ℤ) ^ primePowerScale (paddedExponent p n)) where
  circuit := cyclicFullProduct n (p ^ paddedExponent p n)
    (primePowerCircuit p (paddedExponent p n))
    (primeNormalize p (Nat.log p (2 * n) + 1) hp)
  correct := by
    intro R _ x
    by_cases hR : Nontrivial R
    · letI := hR
      have hlen : 2 * n ≤ (p - 1) * p ^ (Nat.log p (2 * n) + 1) := by
        simpa [paddedExponent] using paddedExponent_capacity hp.two_le hn
      have hD : (p - 1) * p ^ (Nat.log p (2 * n) + 1) ≤ p ^ paddedExponent p n := by
        change (p - 1) * p ^ (Nat.log p (2 * n) + 1) ≤ p ^ ((Nat.log p (2 * n) + 1) + 1)
        rw [pow_succ p (Nat.log p (2 * n) + 1)]
        simpa [Nat.mul_comm] using
          Nat.mul_le_mul_right (p ^ (Nat.log p (2 * n) + 1)) (Nat.sub_le p 1)
      have hdegree : (Polynomial.cyclotomic (p ^ paddedExponent p n) R).degree =
          (((p - 1) * p ^ (Nat.log p (2 * n) + 1) : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_cyclotomic, Nat.totient_prime_pow hp
          (show 0 < paddedExponent p n by have := paddedExponent_ge_two p n; omega)]
        simp [paddedExponent, Nat.mul_comm]
      have h := cyclicFullProduct_correct n (p ^ paddedExponent p n)
        ((p - 1) * p ^ (Nat.log p (2 * n) + 1)) hlen hD hdegree
        (p ^ primePowerScale (paddedExponent p n))
        (primePowerCircuit p (paddedExponent p n))
        (primeNormalize p (Nat.log p (2 * n) + 1) hp)
        (primePowerCircuit_correct p hp (paddedExponent p n) R)
        (primeNormalize_correct p (Nat.log p (2 * n) + 1) hp)
        (primeNormalize_tail p (Nat.log p (2 * n) + 1) hp) x
      simpa only [Int.cast_pow, Int.cast_natCast, Nat.cast_pow] using h
    · letI : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
      exact Subsingleton.elim _ _
theorem primePowerFullMultiplier_cost (p n : ℕ) [NeZero p]
    (hp : p.Prime) (hn : 1 ≤ n) :
    (primePowerFullMultiplier p n hp hn).circuit.cost =
      (primePowerCircuit p (paddedExponent p n)).cost +
        2 * (p - 1) * p ^ (Nat.log p (2 * n) + 1) := by
  simp only [primePowerFullMultiplier]
  erw [cyclicFullProduct_cost, primeNormalize_cost p (Nat.log p (2 * n) + 1) hp]
theorem primePowerFullMultiplier_constantBits (p n : ℕ) [NeZero p]
    (hp : p.Prime) (hn : 1 ≤ n) :
    (primePowerFullMultiplier p n hp hn).circuit.constantBits = 0 := by
  simp only [primePowerFullMultiplier, cyclicFullProduct, Circuit.comp_constantBits,
    cyclicInput_constantBits, primePowerCircuit_constantBits,
    Circuit.constantBits, Nat.add_zero, Nat.zero_add]
  exact primeNormalize_constantBits p (Nat.log p (2 * n) + 1) hp
theorem primePowerFullMultiplier_cost_le (p n : ℕ) [NeZero p]
    (hp : p.Prime) (hp3 : p ≤ 3) (hn : 1 ≤ n) :
    (primePowerFullMultiplier p n hp hn).circuit.cost ≤
      576 * n * (Nat.log 2 (2 * n) + 1) ^ 3 := by
  have hmain := primePowerCircuit_cost_le p hp.two_le hp3 (paddedExponent p n)
  have hsize := paddedExponent_total_length_small hp.two_le hp3 hn
  have hlog := paddedExponent_logBound hp.two_le hn
  have hpow : (max 1 (paddedExponent p n - 1)) ^ 3 ≤
      (Nat.log 2 (2 * n) + 1) ^ 3 := Nat.pow_le_pow_left hlog 3
  have hD : (p - 1) * p ^ (Nat.log p (2 * n) + 1) ≤ p ^ paddedExponent p n := by
    change (p - 1) * p ^ (Nat.log p (2 * n) + 1) ≤ p ^ ((Nat.log p (2 * n) + 1) + 1)
    rw [pow_succ p (Nat.log p (2 * n) + 1)]
    simpa [Nat.mul_comm] using
      Nat.mul_le_mul_right (p ^ (Nat.log p (2 * n) + 1)) (Nat.sub_le p 1)
  have hcubepos : 1 ≤ (Nat.log 2 (2 * n) + 1) ^ 3 := Nat.one_le_pow 3 _ (by omega)
  rw [primePowerFullMultiplier_cost]
  have hmain' : (primePowerCircuit p (paddedExponent p n)).cost ≤
      540 * n * (Nat.log 2 (2 * n) + 1) ^ 3 := by
    calc
      _ ≤ 30 * p ^ paddedExponent p n * (max 1 (paddedExponent p n - 1)) ^ 3 := hmain
      _ ≤ 30 * (18 * n) * (Nat.log 2 (2 * n) + 1) ^ 3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 30 hsize) hpow
      _ = _ := by ring
  have hnorm : 2 * (p - 1) * p ^ (Nat.log p (2 * n) + 1) ≤ 36 * n := by
    nlinarith
  nlinarith
end DivisionFree.PolynomialArithmetic
end
section
namespace DivisionFree.Fourier
private theorem transported_multiplications {a b : ℕ} (h : a = b)
    (C : Circuit (ZMod a) (ZMod a)) : (h ▸ C).multiplications = C.multiplications := by
  cases h
  rfl
theorem primeNormalize_multiplications (p q : ℕ) (hp : p.Prime) :
    (primeNormalize p q hp).multiplications = 0 := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hidx : (p - 1 + 1) * p ^ q = p ^ (q + 1) := by
    rw [Nat.sub_add_cancel hp.one_le, pow_succ]
    simp [Nat.mul_comm]
  change (hidx ▸ cyclicNormalize (p - 1) (p ^ q)).multiplications = 0
  rw [transported_multiplications]
  exact cyclicNormalize_multiplications _ _
theorem cyclicFullProduct_multiplications (n m : ℕ) [NeZero m]
    (P : Circuit (Bool × ZMod m) (ZMod m)) (N : Circuit (ZMod m) (ZMod m)) :
    (cyclicFullProduct n m P N).multiplications =
      P.multiplications + N.multiplications := by
  simp [cyclicFullProduct, cyclicInput_multiplications]
end DivisionFree.Fourier
namespace DivisionFree.PolynomialArithmetic
open Fourier
theorem primePowerFullMultiplier_multiplications (p n : ℕ) [NeZero p]
    (hp : p.Prime) (hn : 1 ≤ n) :
    (primePowerFullMultiplier p n hp hn).circuit.multiplications =
    (primePowerCircuit p (paddedExponent p n)).multiplications := by
  simp only [primePowerFullMultiplier, cyclicFullProduct, paddedExponent, primeNormalize]
  change Circuit.multiplications _ + (Circuit.multiplications _ +
    (Circuit.multiplications _ + Circuit.multiplications _)) = _
  erw [cyclicInput_multiplications, transported_multiplications, cyclicNormalize_multiplications]
  simp
theorem combineScaledFullMultipliers_multiplications {n : ℕ} {d e u v : ℤ}
    (A : ScaledFullMultiplier n d) (B : ScaledFullMultiplier n e)
    (hbez : u * d + v * e = 1) :
    (combineScaledFullMultipliers A B hbez).circuit.multiplications =
      A.circuit.multiplications + B.circuit.multiplications + 4 * n := by
  classical
  let post : Circuit (Fin (2 * n) ⊕ Fin (2 * n)) (Fin (2 * n)) :=
    .comp (.bundle (fun k =>
      let left : Circuit (Fin (2 * n) ⊕ Fin (2 * n)) PUnit := .comp
        (.pair (.integer u) (.wire (fun _ : PUnit => Sum.inl k)))
        (.comp (.wire (fun b : Bool => if b then Sum.inr PUnit.unit else Sum.inl PUnit.unit)) .mul)
      let right : Circuit (Fin (2 * n) ⊕ Fin (2 * n)) PUnit := .comp
        (.pair (.integer v) (.wire (fun _ : PUnit => Sum.inr k)))
        (.comp (.wire (fun b : Bool => if b then Sum.inr PUnit.unit else Sum.inl PUnit.unit)) .mul)
      Circuit.sum left right)) (.wire fun k : Fin (2 * n) => (k, PUnit.unit))
  change A.circuit.multiplications + B.circuit.multiplications + post.multiplications = _
  dsimp [post]
  simp only [Circuit.comp_multiplications,
    Circuit.sum_multiplications, Circuit.pair_multiplications,
    Circuit.integer_multiplications, Circuit.wire_multiplications,
    Circuit.mul_multiplications, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  norm_num
  omega
end DivisionFree.PolynomialArithmetic
end
section
namespace DivisionFree.PolynomialArithmetic
open Fourier
universe u
private instance ternaryNonzero : NeZero 3 := ⟨by norm_num⟩
private theorem ternaryPrime : Nat.Prime 3 := by norm_num
noncomputable def ternaryFullMultiplier (n : ℕ) (hn : 1 ≤ n) :
    ScaledFullMultiplier.{u} n ((3 : ℤ) ^ primePowerScale (paddedExponent 3 n)) := by
  refine ⟨cyclicFullProduct n (3 ^ paddedExponent 3 n)
    (ternaryCircuit (paddedExponent 3 n))
    (primeNormalize 3 (Nat.log 3 (2 * n) + 1) ternaryPrime), ?_⟩
  intro R _ x
  by_cases hR : Nontrivial R
  · letI := hR
    have hp : Nat.Prime 3 := ternaryPrime
    have hlen : 2 * n ≤ (3 - 1) * 3 ^ (Nat.log 3 (2 * n) + 1) := by
      simpa [paddedExponent] using paddedExponent_capacity (p := 3) (n := n) (by omega) hn
    have hD : (3 - 1) * 3 ^ (Nat.log 3 (2 * n) + 1) ≤ 3 ^ paddedExponent 3 n := by
      change (3 - 1) * 3 ^ (Nat.log 3 (2 * n) + 1) ≤
        3 ^ ((Nat.log 3 (2 * n) + 1) + 1)
      have hfac : 3 - 1 ≤ 3 := by omega
      calc
        (3 - 1) * 3 ^ (Nat.log 3 (2 * n) + 1) ≤
            3 * 3 ^ (Nat.log 3 (2 * n) + 1) :=
          Nat.mul_le_mul_right _ hfac
        _ = 3 ^ (Nat.log 3 (2 * n) + 1) * 3 := Nat.mul_comm _ _
        _ = 3 ^ ((Nat.log 3 (2 * n) + 1) + 1) := (pow_succ 3 (Nat.log 3 (2 * n) + 1)).symm
    have hdegree : (Polynomial.cyclotomic (3 ^ paddedExponent 3 n) R).degree =
        (((3 - 1) * 3 ^ (Nat.log 3 (2 * n) + 1) : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_cyclotomic, Nat.totient_prime_pow hp
        (show 0 < paddedExponent 3 n by have := paddedExponent_ge_two 3 n; omega)]
      simp [paddedExponent, Nat.mul_comm]
    have h := cyclicFullProduct_correct n (3 ^ paddedExponent 3 n)
      ((3 - 1) * 3 ^ (Nat.log 3 (2 * n) + 1)) hlen hD hdegree
      (3 ^ primePowerScale (paddedExponent 3 n))
      (ternaryCircuit (paddedExponent 3 n))
      (primeNormalize 3 (Nat.log 3 (2 * n) + 1) ternaryPrime)
      (ternaryCircuit_correct (paddedExponent 3 n) R)
      (primeNormalize_correct 3 (Nat.log 3 (2 * n) + 1) hp)
      (primeNormalize_tail 3 (Nat.log 3 (2 * n) + 1) hp) x
    simpa only [Int.cast_pow, Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat] using h
  · letI : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    exact Subsingleton.elim _ _
theorem ternaryFullMultiplier_cost (n : ℕ) (hn : 1 ≤ n) :
    (ternaryFullMultiplier.{u} n hn).circuit.cost =
      (ternaryCircuit (paddedExponent 3 n)).cost +
        4 * 3 ^ (Nat.log 3 (2 * n) + 1) := by
  change (cyclicFullProduct n (3 ^ paddedExponent 3 n)
    (ternaryCircuit (paddedExponent 3 n))
    (primeNormalize 3 (Nat.log 3 (2 * n) + 1) Nat.prime_three)).cost = _
  erw [cyclicFullProduct_cost]
  have h := primeNormalize_cost 3 (Nat.log 3 (2 * n) + 1) Nat.prime_three
  exact congrArg (fun c => (ternaryCircuit (paddedExponent 3 n)).cost + c) h
theorem ternaryFullMultiplier_multiplications (n : ℕ) (hn : 1 ≤ n) :
    (ternaryFullMultiplier.{u} n hn).circuit.multiplications =
      (ternaryCircuit (paddedExponent 3 n)).multiplications := by
  change (cyclicFullProduct n (3 ^ paddedExponent 3 n)
    (ternaryCircuit (paddedExponent 3 n))
    (primeNormalize 3 (Nat.log 3 (2 * n) + 1) Nat.prime_three)).multiplications = _
  erw [cyclicFullProduct_multiplications]
  have h := primeNormalize_multiplications 3 (Nat.log 3 (2 * n) + 1) Nat.prime_three
  exact (congrArg (fun c => (ternaryCircuit (paddedExponent 3 n)).multiplications + c) h).trans
    (Nat.add_zero _)
theorem ternaryFullMultiplier_constantBits (n : ℕ) (hn : 1 ≤ n) :
    (ternaryFullMultiplier.{u} n hn).circuit.constantBits = 0 := by
  simp only [ternaryFullMultiplier, cyclicFullProduct, Circuit.comp_constantBits,
    cyclicInput_constantBits, ternaryCircuit_constantBits, Circuit.constantBits,
    Nat.zero_add, Nat.add_zero]
  exact primeNormalize_constantBits 3 (Nat.log 3 (2 * n) + 1) Nat.prime_three
theorem ternaryFullMultiplier_cost_le_old (n : ℕ) (hn : 1 ≤ n) :
    (ternaryFullMultiplier.{u} n hn).circuit.cost ≤
      (primePowerFullMultiplier.{u} 3 n Nat.prime_three hn).circuit.cost := by
  rw [ternaryFullMultiplier_cost, primePowerFullMultiplier_cost]
  exact Nat.add_le_add_right (ternaryCircuit_cost_le_old _) _
theorem ternaryFullMultiplier_cost_le (n : ℕ) (hn : 1 ≤ n) :
    (ternaryFullMultiplier.{u} n hn).circuit.cost ≤
      576 * n * (Nat.log 2 (2 * n) + 1) ^ 3 := by
  exact (ternaryFullMultiplier_cost_le_old.{u} n hn).trans
    (primePowerFullMultiplier_cost_le.{u} 3 n Nat.prime_three (by decide) hn)
end DivisionFree.PolynomialArithmetic
end
section
namespace DivisionFree.PolynomialArithmetic
open Fourier
universe u
noncomputable def fastFullMultiplier (n : ℕ) : FullMultiplier.{u} n :=
  if hn : 1 ≤ n then
    combineScaledFullMultipliers
      (primePowerFullMultiplier 2 n Nat.prime_two hn)
      (ternaryFullMultiplier n hn)
      (twoThreeBounded_identity
        (primePowerScale (paddedExponent 2 n)) (primePowerScale (paddedExponent 3 n)))
  else fullSchoolbook n
theorem fastFullMultiplier_correct {R : Type u} [CommRing R]
    (n : ℕ) (x : Bool × Fin n → R) :
    vectorPolynomial (2 * n) ((fastFullMultiplier.{u} n).circuit.eval x) =
      vectorPolynomial n (fun i => x (false, i)) *
        vectorPolynomial n (fun i => x (true, i)) :=
  (fastFullMultiplier.{u} n).correct R x
theorem fastFullMultiplier_constantBits_le (n : ℕ) :
    (fastFullMultiplier n).circuit.constantBits ≤ 30 * n * (Nat.log 2 (2 * n) + 1) := by
  by_cases hn : 1 ≤ n
  · rw [fastFullMultiplier, dif_pos hn, combineScaledFullMultipliers_constantBits,
      primePowerFullMultiplier_constantBits, ternaryFullMultiplier_constantBits,
      Nat.zero_add]
    let a := primePowerScale (paddedExponent 2 n)
    let b := primePowerScale (paddedExponent 3 n)
    have hu := twoThreeBoundedU_size_le a b
    have hv := twoThreeBoundedV_size_le a b
    have ha := primePowerScale_le (paddedExponent 2 n)
    have hb := primePowerScale_le (paddedExponent 3 n)
    have h2 := paddedExponent_logBound (p := 2) (by decide) hn
    have h3 := paddedExponent_logBound (p := 3) (by decide) hn
    have h2pos := paddedExponent_ge_two 2 n
    have h3pos := paddedExponent_ge_two 3 n
    have hbits : (twoThreeBoundedU a b).natAbs.size +
        (twoThreeBoundedV a b).natAbs.size + 2 ≤ 15 * (Nat.log 2 (2 * n) + 1) := by
      dsimp [a, b] at hu hv ⊢
      omega
    calc
      2 * n * ((twoThreeBoundedU a b).natAbs.size +
          (twoThreeBoundedV a b).natAbs.size + 2) ≤
          2 * n * (15 * (Nat.log 2 (2 * n) + 1)) := Nat.mul_le_mul_left (2 * n) hbits
      _ = _ := by ring
  · have hn0 : n = 0 := by omega
    subst n
    simp [fastFullMultiplier, fullSchoolbook, fullSchoolbookCircuit,
      paddingCircuit, schoolbook, Circuit.constantBits]
end DivisionFree.PolynomialArithmetic
end
section
namespace DivisionFree.Fourier
theorem binaryCantorCircuit_cost_le (Q : ℕ) :
    (binaryCantorCircuit Q).cost ≤
      12 * 2 ^ Q * 2 ^ depth Q * (depth Q + 1) := by
  induction Q using Nat.strong_induction_on with
  | h Q ih =>
      by_cases hsmall : Q ≤ 2
      · have hc := binaryCantorCircuit_base_cost_tight Q hsmall
        have hd : depth Q = 0 := by simp [depth, Nat.sub_eq_zero_of_le hsmall]
        rw [hd]
        simp only [pow_zero, Nat.mul_one, zero_add]
        omega
      · by_cases heq : Q = 3
        · subst Q
          have hc := binaryCantorCircuit_base_cost_tight 2 (by omega)
          have hs := binaryCantorCircuit_step_cost_tight 3 (by omega)
          have hs' : (binaryCantorCircuit 3).cost ≤
              4 * (binaryCantorCircuit 2).cost + 208 := by
            simpa [innerExponent, outerExponent] using hs
          norm_num [depth, Nat.size] at hc ⊢
          omega
        · have hQ : 3 < Q := by omega
          let q := innerExponent Q
          let r := outerExponent Q
          have hdepth : depth q + 1 = depth Q := depth_inner_succ Q (by omega)
          have hIH := ih q (innerExponent_lt Q (by omega))
          have hpowp : 2 ^ r * 2 ^ q = 2 ^ Q := by
            rw [← pow_add, Nat.add_comm r q, exponents_sum Q (by omega)]
          have hpow2 : 2 ^ depth q * 2 = 2 ^ depth Q := by
            rw [← hdepth, pow_succ]
          have hrec : 2 * 2 ^ r * (binaryCantorCircuit q).cost ≤
              12 * 2 ^ Q * 2 ^ depth Q * depth Q := by
            calc
              _ ≤ 2 * 2 ^ r * (12 * 2 ^ q * 2 ^ depth q * (depth q + 1)) :=
                Nat.mul_le_mul_left _ hIH
              _ = 12 * (2 ^ r * 2 ^ q) * (2 ^ depth q * 2) * (depth q + 1) := by ring
              _ = _ := by rw [hpowp, hpow2, hdepth]
          have htollbase : Q - 1 ≤ 2 ^ depth Q := by
            have ht := Nat.lt_size_self (Q - 2)
            dsimp [depth]
            omega
          have htoll := Nat.mul_le_mul_left (12 * 2 ^ Q) htollbase
          have hs := binaryCantorCircuit_step_cost_large Q hQ
          change (binaryCantorCircuit Q).cost ≤
            2 * 2 ^ r * (binaryCantorCircuit q).cost + 12 * 2 ^ Q * (Q - 1) at hs
          calc
            _ ≤ _ := hs
            _ ≤ 12 * 2 ^ Q * 2 ^ depth Q * depth Q + 12 * 2 ^ Q * 2 ^ depth Q :=
              Nat.add_le_add hrec htoll
            _ = _ := by ring
theorem binaryCantorCircuit_multiplications_le (Q : ℕ) :
    (binaryCantorCircuit Q).multiplications ≤
      4 * 2 ^ Q * 2 ^ depth Q := by
  apply cantorMultiplications_bound_general 4 2 (by omega) (by omega)
    (fun Q => (binaryCantorCircuit Q).multiplications)
  · intro Q hQ
    exact binaryCantorCircuit_base_multiplications_tight Q hQ
  · intro Q hQ
    rw [binaryCantorCircuit_step_multiplications Q hQ]
theorem ternaryCircuit_cost_le (Q : ℕ) :
    (ternaryCircuit Q).cost ≤
      18 * 3 ^ Q * 2 ^ depth Q * (depth Q + 1) := by
  apply cantorCost_bound 3 (by omega) (by omega) 18
    (fun Q => (ternaryCircuit Q).cost)
  · intro Q hQ
    exact ternaryCircuit_base_cost_le Q hQ
  · intro Q hQ
    exact ternaryCircuit_step_cost_le Q hQ
theorem ternaryCircuit_multiplications_le (Q : ℕ) :
    (ternaryCircuit Q).multiplications ≤
      9 * 3 ^ Q * 2 ^ depth Q := by
  apply cantorMultiplications_bound 3 (by omega) (by omega)
    (fun Q => (ternaryCircuit Q).multiplications)
  · intro Q hQ
    exact ternaryCircuit_base_multiplications_le Q hQ
  · intro Q hQ
    rw [ternaryCircuit_step_multiplications Q hQ]
end DivisionFree.Fourier
namespace DivisionFree.PolynomialArithmetic
open Fourier
theorem binaryFullMultiplier_cantor_cost_le (n : ℕ) (hn : 1 ≤ n) :
    (primePowerFullMultiplier 2 n Nat.prime_two hn).circuit.cost ≤
      208 * n * (Nat.log 2 (2 * n) + 1) *
        (Nat.size (Nat.log 2 (2 * n) + 1) + 1) := by
  rw [primePowerFullMultiplier_cost]
  exact cantorPaddedCost_le 2 n 12
    ((primePowerCircuit 2 (paddedExponent 2 n)).cost)
    (by omega) (by omega) hn (binaryCantorCircuit_cost_le _)
theorem binaryFullMultiplier_cantor_multiplications_le (n : ℕ) (hn : 1 ≤ n) :
    (primePowerFullMultiplier 2 n Nat.prime_two hn).circuit.multiplications ≤
      64 * n * (Nat.log 2 (2 * n) + 1) := by
  rw [primePowerFullMultiplier_multiplications]
  exact cantorPaddedMultiplications_general 2 n 4
    ((primePowerCircuit 2 (paddedExponent 2 n)).multiplications)
    (by omega) hn (binaryCantorCircuit_multiplications_le _)
theorem ternaryFullMultiplier_cantor_cost_le (n : ℕ) (hn : 1 ≤ n) :
    (ternaryFullMultiplier n hn).circuit.cost ≤
      684 * n * (Nat.log 2 (2 * n) + 1) *
        (Nat.size (Nat.log 2 (2 * n) + 1) + 1) := by
  rw [ternaryFullMultiplier_cost]
  exact cantorPaddedCost_le 3 n 18
    ((ternaryCircuit (paddedExponent 3 n)).cost)
    (by omega) (by omega) hn (ternaryCircuit_cost_le _)
theorem ternaryFullMultiplier_cantor_multiplications_le (n : ℕ) (hn : 1 ≤ n) :
    (ternaryFullMultiplier n hn).circuit.multiplications ≤
      324 * n * (Nat.log 2 (2 * n) + 1) := by
  rw [ternaryFullMultiplier_multiplications]
  exact cantorPaddedMultiplications_le 3 n
    ((ternaryCircuit (paddedExponent 3 n)).multiplications)
    (by omega) (by omega) hn (ternaryCircuit_multiplications_le _)
end DivisionFree.PolynomialArithmetic
end
section
namespace DivisionFree.PolynomialArithmetic
universe u
def FullMultiplier.truncate {n : ℕ} (A : FullMultiplier.{u} n) : Multiplier.{u} n where
  circuit := .comp A.circuit (.wire fun j : Fin n => Fin.castLE (by omega) j)
  correct R _ x j := by
    have h := congrArg (fun p : Polynomial R => p.coeff j.val) (A.correct R x)
    rw [vectorPolynomial_coeff_of_lt (2 * n) j.val (A.circuit.eval x) (by omega)] at h
    simpa [Circuit.eval_comp, Fin.castLE] using h
@[simp] theorem FullMultiplier.truncate_cost {n : ℕ} (A : FullMultiplier.{u} n) :
    A.truncate.cost = A.cost := by
  rfl
@[simp] theorem FullMultiplier.truncate_constantBits {n : ℕ}
    (A : FullMultiplier.{u} n) : A.truncate.circuit.constantBits = A.circuit.constantBits := by
  simp [FullMultiplier.truncate, Circuit.constantBits]
noncomputable def fastMultiplier (n : ℕ) : Multiplier.{u} n :=
  (fastFullMultiplier.{u} n).truncate
theorem fastMultiplier_correct {R : Type u} [CommRing R]
    (n : ℕ) (x : Bool × Fin n → R) (j : Fin n) :
    (fastMultiplier.{u} n).circuit.eval x j =
      (vectorPolynomial n (fun i => x (false, i)) *
        vectorPolynomial n (fun i => x (true, i))).coeff j.val :=
  (fastMultiplier.{u} n).correct R x j
theorem fastMultiplier_constantBits_le (n : ℕ) :
    (fastMultiplier n).circuit.constantBits ≤ 30 * n * (Nat.log 2 (2 * n) + 1) := by
  simpa [fastMultiplier] using fastFullMultiplier_constantBits_le n
theorem Multiplier.polynomial_correct {n : ℕ} (A : Multiplier.{u} n)
    {R : Type u} [CommRing R] (x : Bool × Fin n → R) :
    vectorPolynomial n (A.circuit.eval x) =
      (vectorPolynomial n (fun i => x (false, i)) *
        vectorPolynomial n (fun i => x (true, i))) %ₘ (Polynomial.X ^ n) := by
  classical
  let out := vectorPolynomial n (A.circuit.eval x)
  let prod := vectorPolynomial n (fun i => x (false, i)) *
    vectorPolynomial n (fun i => x (true, i))
  have hcoeff (k : ℕ) (hk : k < n) : out.coeff k = prod.coeff k := by
    simpa [out, prod, vectorPolynomial_coeff_of_lt n k (A.circuit.eval x) hk] using
      A.correct R x ⟨k, hk⟩
  have hdiv : (Polynomial.X : Polynomial R) ^ n ∣ prod - out := by
    rw [Polynomial.X_pow_dvd_iff]
    intro k hk
    simp only [Polynomial.coeff_sub, hcoeff k hk, sub_self]
  by_cases hR : Nontrivial R
  · letI := hR
    have hdeg : out.degree < Polynomial.degree ((Polynomial.X : Polynomial R) ^ n) := by
      rw [Polynomial.degree_X_pow]
      simpa [out, vectorPolynomial] using Polynomial.ofFn_degree_lt (A.circuit.eval x)
    have hmod := Polynomial.modByMonic_eq_of_dvd_sub
      (Polynomial.monic_X_pow (R := R) n) hdiv
    have hout := (Polynomial.modByMonic_eq_self_iff
      (Polynomial.monic_X_pow (R := R) n)).2 hdeg
    change out = prod %ₘ (Polynomial.X ^ n)
    rw [← hout]
    exact hmod.symm
  · letI : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    exact Subsingleton.elim _ _
end DivisionFree.PolynomialArithmetic
end
section
namespace DivisionFree.PolynomialArithmetic
open Fourier
universe u
theorem fastFullMultiplier_cantor_cost_le (n : ℕ) :
    (fastFullMultiplier.{u} n).cost ≤
      893 * n * (Nat.log 2 (2 * n) + 1) *
        (Nat.size (Nat.log 2 (2 * n) + 1) + 1) := by
  by_cases hn : 1 ≤ n
  · rw [fastFullMultiplier, dif_pos hn]
    have hmerge := combineScaledFullMultipliers_cost_le
      (primePowerFullMultiplier.{u} 2 n Nat.prime_two hn)
      (ternaryFullMultiplier.{u} n hn)
      (twoThreeBounded_identity
        (primePowerScale (paddedExponent 2 n)) (primePowerScale (paddedExponent 3 n)))
    have h2 := binaryFullMultiplier_cantor_cost_le.{u} n hn
    have h3 := ternaryFullMultiplier_cantor_cost_le.{u} n hn
    have hlog : 0 < Nat.log 2 (2 * n) := Nat.log_pos (by omega) (by omega)
    have hL : 2 ≤ Nat.log 2 (2 * n) + 1 := by omega
    have hsize : 2 ≤ Nat.size (Nat.log 2 (2 * n) + 1) := by
      have h := Nat.size_le_size hL
      exact h
    have hfactor : 6 ≤ (Nat.log 2 (2 * n) + 1) *
        (Nat.size (Nat.log 2 (2 * n) + 1) + 1) := by nlinarith
    have hnscale := Nat.mul_le_mul_left n hfactor
    nlinarith
  · have hn0 : n = 0 := by omega
    rw [fastFullMultiplier, dif_neg hn]
    simpa [hn0] using fullSchoolbook_cost_le n
theorem fastFullMultiplier_multiplications_le (n : ℕ) :
    (fastFullMultiplier.{u} n).circuit.multiplications ≤
      390 * n * (Nat.log 2 (2 * n) + 1) := by
  by_cases hn : 1 ≤ n
  · rw [fastFullMultiplier, dif_pos hn, combineScaledFullMultipliers_multiplications]
    have h2 := binaryFullMultiplier_cantor_multiplications_le.{u} n hn
    have h3 := ternaryFullMultiplier_cantor_multiplications_le.{u} n hn
    have hlog : 0 < Nat.log 2 (2 * n) := Nat.log_pos (by omega) (by omega)
    have hnscale : 2 * n ≤ n * (Nat.log 2 (2 * n) + 1) := by nlinarith
    nlinarith
  · have hn0 : n = 0 := by omega
    have hc := fastFullMultiplier_cantor_cost_le.{u} n
    have hm : (fastFullMultiplier.{u} n).circuit.multiplications ≤ (fastFullMultiplier.{u} n).cost := by
      unfold FullMultiplier.cost Circuit.cost
      omega
    simpa [hn0] using hm.trans hc
theorem fastFullMultiplier_cantor_log_cost_le (n : ℕ) :
    (fastFullMultiplier.{u} n).cost ≤
      893 * n * (Nat.log 2 (2 * n) + 1) *
        (Nat.log 2 (Nat.log 2 (2 * n) + 1) + 2) := by
  have hsize : Nat.size (Nat.log 2 (2 * n) + 1) ≤
      Nat.log 2 (Nat.log 2 (2 * n) + 1) + 1 :=
    Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) _)
  exact (fastFullMultiplier_cantor_cost_le.{u} n).trans
    (Nat.mul_le_mul_left _ (by omega))
theorem fastFullMultiplier_additions_negations_le (n : ℕ) :
    (fastFullMultiplier.{u} n).circuit.additions + (fastFullMultiplier.{u} n).circuit.negations ≤
      893 * n * (Nat.log 2 (2 * n) + 1) *
        (Nat.log 2 (Nat.log 2 (2 * n) + 1) + 2) := by
  have hc := fastFullMultiplier_cantor_log_cost_le.{u} n
  have hle : (fastFullMultiplier.{u} n).circuit.additions + (fastFullMultiplier.{u} n).circuit.negations ≤
      (fastFullMultiplier.{u} n).cost := by
    unfold FullMultiplier.cost Circuit.cost
    omega
  exact hle.trans hc
theorem fastMultiplier_cantor_cost_le (n : ℕ) :
    (fastMultiplier.{u} n).cost ≤
      893 * n * (Nat.log 2 (2 * n) + 1) *
        (Nat.log 2 (Nat.log 2 (2 * n) + 1) + 2) := by
  exact fastFullMultiplier_cantor_log_cost_le.{u} n
end DivisionFree.PolynomialArithmetic
end
section
namespace DivisionFree
universe u
open PolynomialArithmetic
namespace Circuit
def truncatedLiftAdd (q : ℕ) : Circuit (Bool × Fin q) (PUnit × Fin q) :=
  .comp (.bundle fun i : Fin q =>
      .comp (.wire fun b : Bool => (b, i)) .add)
    (.wire fun (o, i) => (i, o))
def truncatedLiftNeg (q : ℕ) : Circuit (PUnit × Fin q) (PUnit × Fin q) :=
  .comp (.bundle fun i : Fin q =>
      .comp (.wire fun _ : PUnit => (PUnit.unit, i)) .neg)
    (.wire fun (o, i) => (i, o))
noncomputable def truncatedLiftMul (q : ℕ) : Circuit (Bool × Fin q) (PUnit × Fin q) :=
  .comp
    ((PolynomialArithmetic.fastMultiplier.{u} q).circuit)
    (.wire fun (_o, i) => i)
end Circuit
noncomputable def truncatedLiftAux {I O : Type} (q : ℕ) (fO : Fintype O) : Circuit I O →
    Circuit (I × Fin q) (O × Fin q)
  | .wire select => .wire fun (o, i) => (select o, i)
  | .zero => .zero
  | .integer z =>
      .comp (.pair (.integer z) (.zero : Circuit (I × Fin q) PUnit))
        (.wire fun (_o, i) => if i.val = 0 then Sum.inl PUnit.unit else Sum.inr PUnit.unit)
  | .add => Circuit.truncatedLiftAdd q
  | .neg => Circuit.truncatedLiftNeg q
  | .mul => Circuit.truncatedLiftMul.{u} q
  | @Circuit.comp _ J O inst first second => by
      letI := inst
      exact .comp (truncatedLiftAux q inst first) (truncatedLiftAux q fO second)
  | @Circuit.pair _ A B left right => by
      letI : Fintype (A ⊕ B) := fO
      letI : Fintype A := Fintype.ofInjective (fun a : A => (Sum.inl a : A ⊕ B)) (by
        intro a b h
        exact Sum.inl.inj h)
      letI : Fintype B := Fintype.ofInjective (fun b : B => (Sum.inr b : A ⊕ B)) (by
        intro a b h
        exact Sum.inr.inj h)
      exact .comp (.pair (truncatedLiftAux q inferInstance left)
          (truncatedLiftAux q inferInstance right))
        (.wire fun (o, i) => match o with
          | Sum.inl a => Sum.inl (a, i)
          | Sum.inr b => Sum.inr (b, i))
  | @Circuit.bundle _ J A inst branches => by
      classical
      letI := inst
      letI : Fintype (J × A) := fO
      by_cases h : Nonempty J
      · letI : Fintype A := Fintype.ofInjective (fun o => (Classical.choice h, o))
          (by intro a b e; exact (Prod.mk.inj e).2)
        exact .comp (.bundle fun j => truncatedLiftAux q inferInstance (branches j))
          (.wire fun ((j, o), i) => (j, (o, i)))
      · exact .zero
noncomputable def truncatedLift {I O : Type} [Fintype O] (q : ℕ) (C : Circuit I O) :
    Circuit (I × Fin q) (O × Fin q) :=
  truncatedLiftAux.{u} q ‹Fintype O› C
namespace Circuit
variable {I O : Type}
@[simp] theorem truncatedLift_wire (q : ℕ) [Fintype O] (select : O → I) :
    truncatedLift q (wire select) = wire (fun (o, i) => (select o, i)) := by
  simp [truncatedLift, truncatedLiftAux]
@[simp] theorem truncatedLift_zero (q : ℕ) [Fintype O] :
    truncatedLift q (zero : Circuit I O) = zero := by simp [truncatedLift, truncatedLiftAux]
@[simp] theorem truncatedLift_integer (q : ℕ) [Fintype O] (z : ℤ) :
    truncatedLift q (integer z : Circuit I O) =
      comp (pair (integer z) (zero : Circuit (I × Fin q) PUnit))
        (wire fun (_o, i) => if i.val = 0 then Sum.inl PUnit.unit else Sum.inr PUnit.unit) := by
  simp [truncatedLift, truncatedLiftAux]
end Circuit
namespace Circuit
variable {I O : Type}
theorem truncatedLift_add_cost (q : ℕ) :
    (Circuit.truncatedLiftAdd q).cost = q := by
  simp [truncatedLiftAdd, Circuit.bundle_cost]
theorem truncatedLift_neg_cost (q : ℕ) :
    (Circuit.truncatedLiftNeg q).cost = q := by
  simp [truncatedLiftNeg, Circuit.bundle_cost]
theorem truncatedLift_mul_cost (q : ℕ) :
    (Circuit.truncatedLiftMul.{u} q).cost =
      (PolynomialArithmetic.fastMultiplier.{u} q).cost := by
  rfl
end Circuit
end DivisionFree
end
section
namespace DivisionFree
universe u
namespace PolynomialArithmetic
theorem toTruncated_neg {R : Type*} [CommRing R] {q : ℕ}
    (x : Fin q → R) :
    toTruncated (-x) = -toTruncated x := by
  have h : toTruncated (-x) + toTruncated x = 0 := by
    rw [← toTruncated_add, neg_add_cancel]
    exact toTruncated_zero
  exact (eq_neg_of_add_eq_zero_left h)
theorem toTruncated_constant {R : Type*} [CommRing R] {q : ℕ}
    (z : R) :
    toTruncated (fun i : Fin q => if i.val = 0 then z else 0) =
      (z : TruncatedRing R q) := by
  classical
  change AdjoinRoot.mk ((Polynomial.X : Polynomial R) ^ q)
      (vectorPolynomial q (fun i : Fin q => if i.val = 0 then z else 0)) =
    AdjoinRoot.mk ((Polynomial.X : Polynomial R) ^ q) (Polynomial.C z)
  rw [AdjoinRoot.mk_eq_mk]
  apply (Polynomial.X_pow_dvd_iff).2
  intro i hi
  rw [Polynomial.coeff_sub]
  have hv : (vectorPolynomial q (fun j : Fin q => if j.val = 0 then z else 0)).coeff i =
      (Polynomial.C z).coeff i := by
    by_cases h0 : i = 0
    · subst i
      rw [vectorPolynomial_coeff_of_lt q 0 _ hi]
      simp
    · by_cases hq : i < q
      · rw [vectorPolynomial_coeff_of_lt q i _ hq]
        rw [Polynomial.coeff_C_of_ne_zero h0]
        simp [h0]
      · rw [vectorPolynomial_coeff_eq_zero_of_ge q i _ (Nat.le_of_not_gt hq)]
        simp [Polynomial.coeff_C, h0]
  rw [hv]
  exact sub_self _
end PolynomialArithmetic
namespace Circuit
open PolynomialArithmetic
theorem truncatedLiftMul_eval {R : Type u} [CommRing R] (q : ℕ)
    (x : Bool × Fin q → R) :
    toTruncated (fun i : Fin q =>
      (truncatedLiftMul.{u} q).eval x (PUnit.unit, i)) =
      toTruncated (fun i => x (false, i)) * toTruncated (fun i => x (true, i)) := by
  have hv : (fun i : Fin q =>
      (truncatedLiftMul.{u} q).eval x (PUnit.unit, i)) =
      mulVector (fun i => x (false, i)) (fun i => x (true, i)) := by
    funext i
    simp [truncatedLiftMul, Circuit.eval_comp, fastMultiplier_correct, mulVector]
  rw [hv]
  exact toTruncated_mulVector _ _
set_option maxHeartbeats 1000000 in
theorem truncatedLiftAux_correct {R : Type u} [CommRing R]
    {I O : Type} (q : ℕ) (fO : Fintype O) (C : Circuit I O)
    (x : I × Fin q → R) (o : O) :
    toTruncated (fun i : Fin q => (truncatedLiftAux.{u} q fO C).eval x (o, i)) =
      C.eval (fun j => toTruncated (fun i : Fin q => x (j, i))) o := by
  classical
  induction C with
  | wire select =>
      simp [truncatedLiftAux, Circuit.eval]
  | zero =>
      simp [truncatedLiftAux, toTruncated_zero]
  | integer z =>
      have hv : (fun i : Fin q =>
          (truncatedLiftAux.{u} q fO (.integer z)).eval x (o, i)) =
          (fun i => if i.val = 0 then (z : R) else 0) := by
        funext i
        by_cases h : i.val = 0 <;>
          simp [truncatedLiftAux, Circuit.eval_comp, Circuit.eval_wire, h]
      rw [hv]
      simpa using toTruncated_constant (z : R)
  | add =>
      simp only [truncatedLiftAux, truncatedLiftAdd, Circuit.eval_comp,
        Circuit.eval_bundle, Circuit.eval_wire, Circuit.eval_add]
      change toTruncated ((fun i : Fin q => x (false, i)) +
        (fun i : Fin q => x (true, i))) = _
      exact toTruncated_add _ _
  | neg =>
      simp only [truncatedLiftAux, truncatedLiftNeg, Circuit.eval_comp,
        Circuit.eval_bundle, Circuit.eval_wire, Circuit.eval_neg]
      change toTruncated (-(fun i : Fin q => x (PUnit.unit, i))) = _
      exact toTruncated_neg _
  | mul =>
      cases o
      simp only [truncatedLiftAux, Circuit.eval_mul]
      exact truncatedLiftMul_eval (R := R) q x
  | @comp I J O inst first second ihFirst ihSecond =>
      letI := inst
      simp only [truncatedLiftAux, Circuit.eval_comp]
      calc
        toTruncated (fun i : Fin q =>
            (truncatedLiftAux.{u} q fO second).eval
              ((truncatedLiftAux.{u} q inst first).eval x) (o, i)) =
          second.eval (fun j => toTruncated (fun i : Fin q =>
            (truncatedLiftAux.{u} q inst first).eval x (j, i))) o := by
              exact ihSecond fO (fun p : J × Fin q =>
                (truncatedLiftAux.{u} q inst first).eval x p) o
        _ = second.eval
            (fun j => first.eval (fun a => toTruncated (fun i : Fin q => x (a, i))) j) o := by
              congr 1
              funext j
              exact ihFirst inst x j
  | @pair I O P left right ihLeft ihRight =>
      letI : Fintype (O ⊕ P) := fO
      letI : Fintype O := Fintype.ofInjective (fun a : O => (Sum.inl a : O ⊕ P))
        (by intro a b h; exact Sum.inl.inj h)
      letI : Fintype P := Fintype.ofInjective (fun b : P => (Sum.inr b : O ⊕ P))
        (by intro a b h; exact Sum.inr.inj h)
      cases o with
      | inl a =>
          simpa only [truncatedLiftAux, Circuit.eval_comp, Circuit.eval_pair_inl,
            Circuit.eval_wire] using ihLeft ‹Fintype O› x a
      | inr b =>
          simpa only [truncatedLiftAux, Circuit.eval_comp, Circuit.eval_pair_inr,
            Circuit.eval_wire] using ihRight ‹Fintype P› x b
  | @bundle I J O inst branches ih =>
      letI := inst
      cases o with
      | mk j a =>
          letI : Fintype (J × O) := fO
          have hJ : Nonempty J := ⟨j⟩
          letI : Fintype O := Fintype.ofInjective
            (fun z => (Classical.choice hJ, z))
            (by intro x y h; exact congrArg Prod.snd h)
          simpa only [truncatedLiftAux,
            dif_pos hJ, Circuit.eval_comp,
            Circuit.eval_bundle, Circuit.eval_wire] using ih j ‹Fintype O› x a
theorem truncatedLift_correct {R : Type u} [CommRing R]
    {I O : Type} [Fintype O] (q : ℕ) (C : Circuit I O)
    (x : I × Fin q → R) (o : O) :
    toTruncated (fun i : Fin q => (truncatedLift.{u} q C).eval x (o, i)) =
      C.eval (fun j => toTruncated (fun i : Fin q => x (j, i))) o := by
  exact truncatedLiftAux_correct q ‹Fintype O› C x o
end Circuit
end DivisionFree
end
section
namespace DivisionFree.PolynomialArithmetic
universe u
def newtonStepCircuit {n : ℕ} (A : Multiplier.{u} n) :
    Circuit (Bool × Fin n) (Fin n) :=
  .comp (.pair (.wire fun i : Fin n => (true, i)) A.circuit)
    (.comp
      (.pair (.wire fun i : Fin n => Sum.inl i)
        (.comp (.wire fun i : Fin n => Sum.inr i) (twoMinus n)))
      (.comp (.wire fun j : Bool × Fin n => if j.1 then Sum.inr j.2 else Sum.inl j.2)
        A.circuit))
theorem newtonStepCircuit_cost {n : ℕ} (A : Multiplier.{u} n) :
    (newtonStepCircuit A).cost = 2 * A.cost + (twoMinus n).cost := by
  simp [newtonStepCircuit, Multiplier.cost]
  omega
theorem newtonStepCircuit_constantBits {n : ℕ} (A : Multiplier.{u} n) :
    (newtonStepCircuit A).constantBits =
      2 * A.circuit.constantBits + (twoMinus n).constantBits := by
  simp [newtonStepCircuit, Circuit.constantBits]
  omega
theorem newtonStepCircuit_polynomial {n : ℕ} (A : Multiplier.{u} n)
    {R : Type u} [CommRing R] (x : Bool × Fin n → R) :
    vectorPolynomial n ((newtonStepCircuit A).eval x) =
      (vectorPolynomial n (fun i => x (true, i)) *
        ((Polynomial.C (2 : R) -
          (vectorPolynomial n (fun i => x (false, i)) *
            vectorPolynomial n (fun i => x (true, i))) %ₘ (Polynomial.X ^ n)) %ₘ
              (Polynomial.X ^ n))) %ₘ (Polynomial.X ^ n) := by
  have heval : (newtonStepCircuit A).eval x = A.circuit.eval
      (fun j : Bool × Fin n => if j.1 then (twoMinus n).eval (A.circuit.eval x) j.2
        else x (true, j.2)) := by
    funext i
    simp only [newtonStepCircuit, Circuit.eval_comp]
    apply congrArg (fun z : Bool × Fin n → R => A.circuit.eval z i)
    funext j
    rcases j with ⟨b, j⟩
    cases b <;> simp
  rw [heval, A.polynomial_correct]
  simp only [Bool.false_eq_true, if_false, if_true]
  rw [vectorPolynomial_twoMinus_mod, A.polynomial_correct]
theorem mk_modByMonic {R : Type*} [CommRing R] (f g : Polynomial R) :
    AdjoinRoot.mk f (g %ₘ f) = AdjoinRoot.mk f g :=
  AdjoinRoot.mk_eq_mk.mpr (Polynomial.dvd_modByMonic_sub g f)
theorem residual_mod_left_iff {R : Type*} [CommRing R] (q u v : Polynomial R) :
    q ∣ 1 - (u %ₘ q) * v ↔ q ∣ 1 - u * v := by
  rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.mk_eq_zero]
  simp only [map_sub, map_one, map_mul, mk_modByMonic]
theorem newtonStepCircuit_quotient {n : ℕ} (A : Multiplier.{u} n)
    {R : Type u} [CommRing R] (x : Bool × Fin n → R) :
    AdjoinRoot.mk (Polynomial.X ^ n)
        (vectorPolynomial n ((newtonStepCircuit A).eval x)) =
      AdjoinRoot.mk (Polynomial.X ^ n)
        (Newton.step (vectorPolynomial n (fun i => x (false, i)))
          (vectorPolynomial n (fun i => x (true, i)))) := by
  rw [newtonStepCircuit_polynomial]
  simp only [mk_modByMonic, map_mul, map_sub, Newton.step, map_ofNat]
theorem newtonStepCircuit_residual {n : ℕ} (A : Multiplier.{u} n)
    {R : Type u} [CommRing R] (x : Bool × Fin n → R) (h : ℕ) (hn : n ≤ 2 * h)
    (hx : (Polynomial.X : Polynomial R) ^ h ∣
      1 - vectorPolynomial n (fun i => x (false, i)) *
        vectorPolynomial n (fun i => x (true, i))) :
    (Polynomial.X : Polynomial R) ^ n ∣
      1 - vectorPolynomial n (fun i => x (false, i)) *
        vectorPolynomial n ((newtonStepCircuit A).eval x) := by
  have hstep := Newton.precision_doubles Polynomial.X
    (vectorPolynomial n (fun i => x (false, i)))
    (vectorPolynomial n (fun i => x (true, i))) h hx
  have hdiv : (Polynomial.X : Polynomial R) ^ n ∣
      1 - vectorPolynomial n (fun i => x (false, i)) *
        Newton.step (vectorPolynomial n (fun i => x (false, i)))
          (vectorPolynomial n (fun i => x (true, i))) :=
    dvd_trans (pow_dvd_pow Polynomial.X hn) hstep
  rw [← AdjoinRoot.mk_eq_zero] at hdiv ⊢
  simp only [map_sub, map_one, map_mul] at hdiv ⊢
  rw [newtonStepCircuit_quotient]
  exact hdiv
end DivisionFree.PolynomialArithmetic
end
section
namespace DivisionFree.PolynomialArithmetic
universe u
noncomputable def quotientFromInverse (n : ℕ) :
    Circuit (Fin n ⊕ Fin (2 * n)) (Fin n) :=
  .comp (.pair (.comp (.wire Sum.inr) (highReverse n)) (.wire Sum.inl))
    (.comp (.wire fun j : Bool × Fin n => if j.1 then Sum.inr j.2 else Sum.inl j.2)
      (.comp (fastMultiplier.{u} n).circuit (reverseVector n)))
theorem quotientFromInverse_cost (n : ℕ) :
    (quotientFromInverse.{u} n).cost = (fastMultiplier.{u} n).cost := by
  simp [quotientFromInverse, highReverse_cost, reverseVector_cost, Multiplier.cost]
theorem quotientFromInverse_constantBits (n : ℕ) :
    (quotientFromInverse.{u} n).constantBits = (fastMultiplier.{u} n).circuit.constantBits := by
  simp [quotientFromInverse, Circuit.constantBits, highReverse_constantBits,
    reverseVector_constantBits]
theorem quotientFromInverse_polynomial {R : Type u} [CommRing R]
    (n : ℕ) (v : Fin n → R) (h : Fin (2 * n) → R) :
    vectorPolynomial n ((quotientFromInverse.{u} n).eval (Sum.elim v h)) =
      Polynomial.reflect (n - 1)
        (((Polynomial.reflect (2 * n - 1) (vectorPolynomial (2 * n) h) %ₘ
          (Polynomial.X ^ n)) * vectorPolynomial n v) %ₘ (Polynomial.X ^ n)) := by
  let x : Bool × Fin n → R := fun j =>
    if j.1 then v j.2 else (highReverse n).eval h j.2
  have heval : (quotientFromInverse.{u} n).eval (Sum.elim v h) =
      (reverseVector n).eval ((fastMultiplier.{u} n).circuit.eval x) := by
    funext i
    simp only [quotientFromInverse, Circuit.eval_comp, reverseVector_eval]
    apply congrArg (fun z : Bool × Fin n → R =>
      (fastMultiplier.{u} n).circuit.eval z (Fin.rev i))
    funext j
    rcases j with ⟨b, j⟩
    cases b <;> simp [x]
  rw [heval, vectorPolynomial_reverse, (fastMultiplier.{u} n).polynomial_correct]
  simp only [x, Bool.false_eq_true, if_false, if_true]
  rw [vectorPolynomial_highReverse_mod]
theorem monicQuotient_reflection {R : Type*} [CommRing R] [Nontrivial R]
    (n : ℕ) (hn : 0 < n) (F h v : Polynomial R)
    (hF : F.Monic) (hdegF : F.degree = (n : WithBot ℕ))
    (hdegh : h.degree < ((2 * n : ℕ) : WithBot ℕ))
    (hv : (Polynomial.X : Polynomial R) ^ n ∣ 1 - Polynomial.reflect n F * v) :
    Polynomial.reflect (n - 1)
      (((Polynomial.reflect (2 * n - 1) h %ₘ (Polynomial.X ^ n)) * v) %ₘ
        (Polynomial.X ^ n)) = h /ₘ F := by
  let φ := AdjoinRoot.mk ((Polynomial.X : Polynomial R) ^ n)
  have hunit : φ (Polynomial.reflect n F) * φ v = 1 := by
    have hh := AdjoinRoot.mk_eq_zero.mpr hv
    simp only [map_sub, map_one, map_mul] at hh
    exact (sub_eq_zero.mp hh).symm
  have hcong : φ (Polynomial.reflect (2 * n - 1) h) =
      φ (Polynomial.reflect n F) * φ (Polynomial.reflect (n - 1) (h /ₘ F)) := by
    have hh := AdjoinRoot.mk_eq_mk.mpr
      (reflect_monicDivision_congruence hn F h hF hdegF hdegh)
    simpa only [map_mul] using hh
  let W := ((Polynomial.reflect (2 * n - 1) h %ₘ (Polynomial.X ^ n)) * v) %ₘ
    (Polynomial.X ^ n)
  have hclass : φ W = φ (Polynomial.reflect (n - 1) (h /ₘ F)) := by
    simp only [W, φ, mk_modByMonic, map_mul]
    change φ (Polynomial.reflect (2 * n - 1) h) * φ v = _
    rw [hcong]
    calc
      (φ (Polynomial.reflect n F) * φ (Polynomial.reflect (n - 1) (h /ₘ F))) * φ v =
          (φ (Polynomial.reflect n F) * φ v) * φ (Polynomial.reflect (n - 1) (h /ₘ F)) := by ring
      _ = _ := by rw [hunit, one_mul]
  have hqnd := (monicDivision_degree_bounds hn F h hF hdegF hdegh).1
  have hrefnd : (Polynomial.reflect (n - 1) (h /ₘ F)).natDegree ≤ n - 1 :=
    Polynomial.natDegree_reflect_le.trans (max_le_iff.mpr ⟨le_rfl, hqnd⟩)
  have hW : W = Polynomial.reflect (n - 1) (h /ₘ F) := by
    apply eq_of_mk_eq_of_degree_lt (Polynomial.X ^ n) (Polynomial.monic_X_pow n)
    · exact Polynomial.degree_modByMonic_lt _ (Polynomial.monic_X_pow n)
    · rw [Polynomial.degree_X_pow]
      exact Polynomial.degree_le_natDegree.trans_lt
        (by exact_mod_cast (show (Polynomial.reflect (n - 1) (h /ₘ F)).natDegree < n by omega))
    · exact hclass
  change Polynomial.reflect (n - 1) W = h /ₘ F
  rw [hW, Polynomial.reflect_reflect]
theorem quotientFromInverse_correct {R : Type u} [CommRing R] [Nontrivial R]
    (n : ℕ) (hn : 0 < n) (F : Polynomial R) (v : Fin n → R) (h : Fin (2 * n) → R)
    (hF : F.Monic) (hdegF : F.degree = (n : WithBot ℕ))
    (hv : (Polynomial.X : Polynomial R) ^ n ∣
      1 - Polynomial.reflect n F * vectorPolynomial n v) :
    vectorPolynomial n ((quotientFromInverse.{u} n).eval (Sum.elim v h)) =
      vectorPolynomial (2 * n) h /ₘ F := by
  classical
  rw [quotientFromInverse_polynomial]
  apply monicQuotient_reflection n hn F _ _ hF hdegF
  · simpa [vectorPolynomial] using Polynomial.ofFn_degree_lt h
  · exact hv
end DivisionFree.PolynomialArithmetic
end
section
namespace DivisionFree.PolynomialArithmetic
universe u
noncomputable def preparedRemainder (n : ℕ) :
    Circuit ((Fin n ⊕ Fin n) ⊕ Fin (2 * n)) (Fin n) :=
  .comp
    (.pair (.wire id)
      (.comp (.wire fun j : Fin n ⊕ Fin (2 * n) => match j with
        | .inl i => .inl (.inr i)
        | .inr i => .inr i) (quotientFromInverse.{u} n)))
    (.comp
      (.pair
        (.wire fun i : Fin n => Sum.inl (Sum.inr (Fin.castLE (by omega) i)))
        (.comp (.wire fun j : Bool × Fin n =>
          if j.1 then Sum.inr j.2 else Sum.inl (Sum.inl (Sum.inl j.2)))
          (fastMultiplier.{u} n).circuit))
      (.comp (.wire fun j : Bool × Fin n => if j.1 then Sum.inr j.2 else Sum.inl j.2)
        (vectorSub n)))
theorem preparedRemainder_cost (n : ℕ) :
    (preparedRemainder.{u} n).cost = 2 * (fastMultiplier.{u} n).cost + 2 * n := by
  simp [preparedRemainder, quotientFromInverse_cost, vectorSub_cost, Multiplier.cost]
  omega
theorem preparedRemainder_constantBits (n : ℕ) :
    (preparedRemainder.{u} n).constantBits = 2 * (fastMultiplier.{u} n).circuit.constantBits := by
  simp [preparedRemainder, Circuit.constantBits, quotientFromInverse_constantBits,
    vectorSub_constantBits]
  omega
theorem preparedRemainder_eval {R : Type u} [CommRing R]
    (n : ℕ) (a v : Fin n → R) (h : Fin (2 * n) → R) (i : Fin n) :
    (preparedRemainder.{u} n).eval (Sum.elim (Sum.elim a v) h) i =
      h (Fin.castLE (by omega) i) - (fastMultiplier.{u} n).circuit.eval
        (fun j : Bool × Fin n => if j.1 then
          (quotientFromInverse.{u} n).eval (Sum.elim v h) j.2 else a j.2) i := by
  have hselect : (fun j : Fin n ⊕ Fin (2 * n) =>
      Sum.elim (Sum.elim a v) h (match j with
        | .inl k => .inl (.inr k)
        | .inr k => .inr k)) = Sum.elim v h := by
    funext j
    cases j <;> rfl
  simp only [preparedRemainder, Circuit.eval_comp_function, Circuit.eval_pair_function,
    Circuit.eval_wire_function, vectorSub_eval, Sum.elim_inl, Sum.elim_inr,
    Bool.false_eq_true, if_false, if_true, hselect]
  congr 1
  apply congrArg (fun x : Bool × Fin n → R => (fastMultiplier.{u} n).circuit.eval x i)
  funext j
  rcases j with ⟨b, j⟩
  cases b <;> rfl
theorem preparedRemainder_polynomial {R : Type u} [CommRing R]
    (n : ℕ) (a v : Fin n → R) (h : Fin (2 * n) → R) :
    vectorPolynomial n ((preparedRemainder.{u} n).eval (Sum.elim (Sum.elim a v) h)) =
      vectorPolynomial (2 * n) h %ₘ (Polynomial.X ^ n) -
        (vectorPolynomial n a *
          vectorPolynomial n ((quotientFromInverse.{u} n).eval (Sum.elim v h))) %ₘ
            (Polynomial.X ^ n) := by
  let q := (quotientFromInverse.{u} n).eval (Sum.elim v h)
  let x : Bool × Fin n → R := fun j => if j.1 then q j.2 else a j.2
  have heval : (preparedRemainder.{u} n).eval (Sum.elim (Sum.elim a v) h) =
      (vectorSub n).eval (fun j : Bool × Fin n => if j.1 then
        (fastMultiplier.{u} n).circuit.eval x j.2 else (resize (2 * n) n).eval h j.2) := by
    funext i
    rw [preparedRemainder_eval, vectorSub_eval]
    simp only [Bool.false_eq_true, if_false, if_true, resize_eval,
      show i.val < 2 * n by omega, dif_pos]
    rfl
  rw [heval, vectorPolynomial_vectorSub]
  simp only [Bool.false_eq_true, if_false, if_true]
  rw [vectorPolynomial_resize_mod, (fastMultiplier.{u} n).polynomial_correct]
  simp only [x, q, Bool.false_eq_true, if_false, if_true]
theorem preparedRemainder_correct {R : Type u} [CommRing R]
    (n : ℕ) (a v : Fin n → R) (h : Fin (2 * n) → R)
    (hv : (Polynomial.X : Polynomial R) ^ n ∣
      1 - Polynomial.reflect n (monicPolynomial n a) * vectorPolynomial n v) :
    vectorPolynomial n ((preparedRemainder.{u} n).eval (Sum.elim (Sum.elim a v) h)) =
      vectorPolynomial (2 * n) h %ₘ monicPolynomial n a := by
  classical
  nontriviality R
  by_cases hn : n = 0
  · subst n
    simp [monicPolynomial, vectorPolynomial]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    let H := vectorPolynomial (2 * n) h
    let F := monicPolynomial n a
    have hF : F.Monic := monicPolynomial_monic n a
    have hdegF : F.degree = (n : WithBot ℕ) := monicPolynomial_degree n a
    have hrem : (H %ₘ F) %ₘ (Polynomial.X ^ n) = H %ₘ F := by
      apply (Polynomial.modByMonic_eq_self_iff (Polynomial.monic_X_pow n)).2
      rw [Polynomial.degree_X_pow, ← hdegF]
      exact Polynomial.degree_modByMonic_lt H hF
    rw [preparedRemainder_polynomial,
      quotientFromInverse_correct n hnpos F v h hF hdegF hv]
    change H %ₘ (Polynomial.X ^ n) -
      (vectorPolynomial n a * (H /ₘ F)) %ₘ (Polynomial.X ^ n) = H %ₘ F
    rw [← Polynomial.sub_modByMonic]
    have hsplit : H - vectorPolynomial n a * (H /ₘ F) =
        H %ₘ F + Polynomial.X ^ n * (H /ₘ F) := by
      have hdiv := Polynomial.modByMonic_add_div H F
      change H %ₘ F + (Polynomial.X ^ n + vectorPolynomial n a) * (H /ₘ F) = H at hdiv
      linear_combination -hdiv
    rw [hsplit, Polynomial.add_modByMonic, Polynomial.self_mul_modByMonic,
      add_zero, hrem]
    exact Polynomial.monic_X_pow n
end DivisionFree.PolynomialArithmetic
end
section
namespace DivisionFree.PolynomialArithmetic
universe u
noncomputable def inversePowerCircuit : (k : ℕ) → Circuit (Fin (2 ^ k)) (Fin (2 ^ k))
  | 0 => .integer 1
  | k + 1 =>
    .comp
      (.pair (.wire id)
        (.comp (resize (2 ^ (k + 1)) (2 ^ k))
          (.comp (inversePowerCircuit k) (resize (2 ^ k) (2 ^ (k + 1))))))
      (.comp (.wire fun j : Bool × Fin (2 ^ (k + 1)) =>
        if j.1 then Sum.inr j.2 else Sum.inl j.2)
        (newtonStepCircuit (fastMultiplier.{u} (2 ^ (k + 1)))))
theorem inversePowerCircuit_correct {R : Type u} [CommRing R]
    (k : ℕ) (x : Fin (2 ^ k) → R) (hx : (vectorPolynomial (2 ^ k) x).coeff 0 = 1) :
    (Polynomial.X : Polynomial R) ^ (2 ^ k) ∣
      1 - vectorPolynomial (2 ^ k) x *
        vectorPolynomial (2 ^ k) ((inversePowerCircuit.{u} k).eval x) := by
  induction k with
  | zero =>
    have hone : vectorPolynomial (2 ^ 0) ((inversePowerCircuit.{u} 0).eval x) = 1 := by
      simp [inversePowerCircuit, vectorPolynomial, Polynomial.ofFn_eq_sum_monomial]
    rw [hone, mul_one]
    simp only [pow_zero, pow_one]
    apply Polynomial.X_dvd_iff.mpr
    simp only [Polynomial.coeff_sub, Polynomial.coeff_one_zero]
    exact sub_eq_zero.mpr hx.symm
  | succ k ih =>
    let small := (resize (2 ^ (k + 1)) (2 ^ k)).eval x
    let v := (inversePowerCircuit.{u} k).eval small
    let y : Bool × Fin (2 ^ (k + 1)) → R := fun j =>
      if j.1 then (resize (2 ^ k) (2 ^ (k + 1))).eval v j.2 else x j.2
    have hsmall : (vectorPolynomial (2 ^ k) small).coeff 0 = 1 := by
      dsimp [small]
      rw [vectorPolynomial_resize_mod, modByMonic_X_pow_coeff,
        if_pos (by positivity), hx]
    have hrec := ih small hsmall
    change (Polynomial.X : Polynomial R) ^ (2 ^ k) ∣
      1 - vectorPolynomial (2 ^ k) small * vectorPolynomial (2 ^ k) v at hrec
    have hrec' : (Polynomial.X : Polynomial R) ^ (2 ^ k) ∣
        1 - vectorPolynomial (2 ^ (k + 1)) x * vectorPolynomial (2 ^ k) v := by
      dsimp [small] at hrec
      rw [vectorPolynomial_resize_mod, residual_mod_left_iff] at hrec
      exact hrec
    have hle : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hy : (Polynomial.X : Polynomial R) ^ (2 ^ k) ∣
        1 - vectorPolynomial (2 ^ (k + 1)) (fun i => y (false, i)) *
          vectorPolynomial (2 ^ (k + 1)) (fun i => y (true, i)) := by
      simp only [y, Bool.false_eq_true, if_false, if_true]
      rw [vectorPolynomial_resize_eq_of_le hle]
      exact hrec'
    have hstep := newtonStepCircuit_residual (fastMultiplier.{u} (2 ^ (k + 1))) y
      (2 ^ k) (by rw [pow_succ]; omega) hy
    have heval : (inversePowerCircuit.{u} (k + 1)).eval x =
        (newtonStepCircuit (fastMultiplier.{u} (2 ^ (k + 1)))).eval y := by
      funext i
      simp only [inversePowerCircuit, Circuit.eval_comp]
      apply congrArg (fun z : Bool × Fin (2 ^ (k + 1)) → R =>
        (newtonStepCircuit (fastMultiplier.{u} (2 ^ (k + 1)))).eval z i)
      funext j
      rcases j with ⟨b, j⟩
      cases b <;> simp [y, v, small]
    rw [heval]
    simpa only [y, Bool.false_eq_true, if_false] using hstep
@[simp] theorem inversePowerCircuit_base_cost : (inversePowerCircuit.{u} 0).cost = 0 := rfl
theorem inversePowerCircuit_step_cost (k : ℕ) :
    (inversePowerCircuit.{u} (k + 1)).cost = (inversePowerCircuit.{u} k).cost +
      2 * (fastMultiplier.{u} (2 ^ (k + 1))).cost + (twoMinus (2 ^ (k + 1))).cost := by
  simp only [inversePowerCircuit, Circuit.comp_cost, Circuit.pair_cost,
    Circuit.wire_cost, resize_cost, newtonStepCircuit_cost]
  omega
@[simp] theorem inversePowerCircuit_base_constantBits :
    (inversePowerCircuit.{u} 0).constantBits = 2 := by decide
theorem inversePowerCircuit_step_constantBits (k : ℕ) :
    (inversePowerCircuit.{u} (k + 1)).constantBits =
      (inversePowerCircuit.{u} k).constantBits +
      2 * (fastMultiplier.{u} (2 ^ (k + 1))).circuit.constantBits +
      (twoMinus (2 ^ (k + 1))).constantBits := by
  simp only [inversePowerCircuit, Circuit.comp_constantBits,
    Circuit.constantBits, resize_constantBits, newtonStepCircuit_constantBits]
  omega
theorem inversePowerCircuit_step_constantBits_le (k : ℕ) :
    (inversePowerCircuit.{u} (k + 1)).constantBits ≤ (inversePowerCircuit.{u} k).constantBits +
      60 * 2 ^ (k + 1) * (k + 3) + 3 := by
  rw [inversePowerCircuit_step_constantBits]
  have hm := fastMultiplier_constantBits_le (2 ^ (k + 1))
  have hlog : Nat.log 2 (2 * 2 ^ (k + 1)) = k + 2 := by
    rw [← pow_succ', Nat.log_pow (by decide)]
  rw [hlog] at hm
  have hsub := twoMinus_constantBits_le (2 ^ (k + 1))
  nlinarith
theorem inversePowerCircuit_constantBits_le (k : ℕ) :
    (inversePowerCircuit.{u} k).constantBits ≤ 120 * 2 ^ k * (k + 2) :=
  newtonBits_recurrence_bound (fun j => (inversePowerCircuit.{u} j).constantBits)
    (le_of_eq inversePowerCircuit_base_constantBits) inversePowerCircuit_step_constantBits_le k
end DivisionFree.PolynomialArithmetic
end
section
namespace DivisionFree.PolynomialArithmetic
universe u
structure NormalizedSeriesInverse (n : ℕ) where
  circuit : Circuit (Fin n) (Fin n)
  correct : ∀ (R : Type u) [CommRing R] (x : Fin n → R),
    (0 < n → (vectorPolynomial n x).coeff 0 = 1) →
    (Polynomial.X : Polynomial R) ^ n ∣
      1 - vectorPolynomial n x * vectorPolynomial n (circuit.eval x)
def NormalizedSeriesInverse.cost {n : ℕ} (A : NormalizedSeriesInverse n) : ℕ := A.circuit.cost
noncomputable def seriesInverseCircuit (n : ℕ) : Circuit (Fin n) (Fin n) :=
  if n = 0 then .zero else
    .comp (resize n (2 ^ Nat.clog 2 n))
      (.comp (inversePowerCircuit.{u} (Nat.clog 2 n)) (resize (2 ^ Nat.clog 2 n) n))
theorem seriesInverseCircuit_correct {R : Type u} [CommRing R]
    (n : ℕ) (x : Fin n → R) (hx : 0 < n → (vectorPolynomial n x).coeff 0 = 1) :
    (Polynomial.X : Polynomial R) ^ n ∣
      1 - vectorPolynomial n x * vectorPolynomial n ((seriesInverseCircuit.{u} n).eval x) := by
  by_cases hn : n = 0
  · subst n
    simp
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hpad := (dyadicPadding_bounds (by omega : 1 ≤ n)).1
    let y := (resize n (2 ^ Nat.clog 2 n)).eval x
    let v := (inversePowerCircuit.{u} (Nat.clog 2 n)).eval y
    have hy : vectorPolynomial (2 ^ Nat.clog 2 n) y = vectorPolynomial n x :=
      vectorPolynomial_resize_eq_of_le hpad x
    have hy0 : (vectorPolynomial (2 ^ Nat.clog 2 n) y).coeff 0 = 1 := by
      rw [hy, hx hnpos]
    have hrec := inversePowerCircuit_correct (Nat.clog 2 n) y hy0
    rw [hy] at hrec
    have hsmall : (Polynomial.X : Polynomial R) ^ n ∣
        1 - vectorPolynomial n x * vectorPolynomial (2 ^ Nat.clog 2 n) v :=
      dvd_trans (pow_dvd_pow Polynomial.X hpad) hrec
    have hout : (seriesInverseCircuit.{u} n).eval x =
        (resize (2 ^ Nat.clog 2 n) n).eval v := by
      funext i
      simp only [seriesInverseCircuit, if_neg hn, Circuit.eval_comp, v, y]
    rw [hout, vectorPolynomial_resize_mod]
    exact Newton.residual_mod _ _ _ hsmall
noncomputable def fastSeriesInverse (n : ℕ) : NormalizedSeriesInverse.{u} n where
  circuit := seriesInverseCircuit.{u} n
  correct _ _ x := seriesInverseCircuit_correct n x
theorem seriesInverseCircuit_constantBits_le (n : ℕ) :
    (seriesInverseCircuit.{u} n).constantBits ≤ 240 * n * (Nat.log 2 (n + 1) + 3) := by
  by_cases hn : n = 0
  · simp [seriesInverseCircuit, hn, Circuit.constantBits]
  · simp only [seriesInverseCircuit, if_neg hn, Circuit.comp_constantBits,
      resize_constantBits, Nat.add_zero, Nat.zero_add]
    exact newtonBits_dyadic_bound (fun j => (inversePowerCircuit.{u} j).constantBits)
      (le_of_eq inversePowerCircuit_base_constantBits)
      inversePowerCircuit_step_constantBits_le (by omega)
theorem fastSeriesInverse_constantBits_le (n : ℕ) :
    (fastSeriesInverse.{u} n).circuit.constantBits ≤ 240 * n * (Nat.log 2 (n + 1) + 3) :=
  seriesInverseCircuit_constantBits_le n
end DivisionFree.PolynomialArithmetic
end
section
namespace DivisionFree.PolynomialArithmetic
universe u
noncomputable def monicPrepare (n : ℕ) : Circuit (Fin n) (Fin n ⊕ Fin n) :=
  .pair (.wire id) (.comp (reverseMonicPrefix n) (fastSeriesInverse.{u} n).circuit)
theorem monicPrepare_eval {R : Type u} [CommRing R] (n : ℕ) (a : Fin n → R) :
    (monicPrepare.{u} n).eval a = Sum.elim a
      ((fastSeriesInverse.{u} n).circuit.eval ((reverseMonicPrefix n).eval a)) := by
  simp [monicPrepare, Circuit.eval_pair_function, Circuit.eval_comp_function,
    Circuit.eval_wire_function]
theorem monicPrepare_inverse {R : Type u} [CommRing R] (n : ℕ) (a : Fin n → R) :
    (Polynomial.X : Polynomial R) ^ n ∣
      1 - Polynomial.reflect n (monicPolynomial n a) *
        vectorPolynomial n (fun i => (monicPrepare.{u} n).eval a (Sum.inr i)) := by
  rw [monicPrepare_eval]
  simp only [Sum.elim_inr]
  have h := (fastSeriesInverse.{u} n).correct R ((reverseMonicPrefix n).eval a)
    (by
      intro hn
      rw [vectorPolynomial_coeff_of_lt n 0 _ hn, reverseMonicPrefix_leading n hn])
  rw [reverseMonicPrefix_reflect_mod] at h
  exact (residual_mod_left_iff _ _ _).mp h
theorem monicPrepare_cost (n : ℕ) :
    (monicPrepare.{u} n).cost = (fastSeriesInverse.{u} n).cost := by
  simp [monicPrepare, reverseMonicPrefix_cost, NormalizedSeriesInverse.cost]
theorem monicPrepare_constantBits_le (n : ℕ) :
    (monicPrepare.{u} n).constantBits ≤
      2 + 240 * n * (Nat.log 2 (n + 1) + 3) := by
  have hp := reverseMonicPrefix_constantBits n
  have hi := fastSeriesInverse_constantBits_le.{u} n
  simp only [monicPrepare, Circuit.constantBits, Nat.zero_add]
  omega
noncomputable def monicReductionCircuit (n : ℕ) :
    Circuit (Fin n ⊕ Fin (2 * n)) (Fin n) :=
  .comp (.pair (.comp (.wire Sum.inl) (monicPrepare.{u} n)) (.wire Sum.inr))
    (preparedRemainder.{u} n)
structure MonicReduction (n : ℕ) where
  circuit : Circuit (Fin n ⊕ Fin (2 * n)) (Fin n)
  correct : ∀ (R : Type u) [CommRing R] (a : Fin n → R) (h : Fin (2 * n) → R),
    vectorPolynomial n (circuit.eval (Sum.elim a h)) =
      vectorPolynomial (2 * n) h %ₘ monicPolynomial n a
def MonicReduction.cost {n : ℕ} (A : MonicReduction n) : ℕ := A.circuit.cost
theorem monicReductionCircuit_correct {R : Type u} [CommRing R]
    (n : ℕ) (a : Fin n → R) (h : Fin (2 * n) → R) :
    vectorPolynomial n ((monicReductionCircuit.{u} n).eval (Sum.elim a h)) =
      vectorPolynomial (2 * n) h %ₘ monicPolynomial n a := by
  simp only [monicReductionCircuit, Circuit.eval_comp_function,
    Circuit.eval_pair_function, Circuit.eval_wire_function, Sum.elim_inl, Sum.elim_inr,
    monicPrepare_eval]
  apply preparedRemainder_correct
  simpa only [monicPrepare_eval, Sum.elim_inr] using monicPrepare_inverse n a
noncomputable def fastMonicReduction (n : ℕ) : MonicReduction.{u} n where
  circuit := monicReductionCircuit.{u} n
  correct _ _ := monicReductionCircuit_correct n
theorem monicReductionCircuit_cost (n : ℕ) :
    (monicReductionCircuit.{u} n).cost =
      (fastSeriesInverse.{u} n).cost + 2 * (fastMultiplier.{u} n).cost + 2 * n := by
  simp [monicReductionCircuit, monicPrepare_cost, preparedRemainder_cost, Nat.add_assoc]
theorem fastMonicReduction_constantBits_le (n : ℕ) :
    (fastMonicReduction.{u} n).circuit.constantBits ≤
      300 * n * (Nat.log 2 (2 * n + 2) + 3) + 2 := by
  have hp := monicPrepare_constantBits_le.{u} n
  have hm := fastMultiplier_constantBits_le.{u} n
  have hlog₁ := Nat.log_mono_right (b := 2) (show n + 1 ≤ 2 * n + 2 by omega)
  have hlog₂ := Nat.log_mono_right (b := 2) (show 2 * n ≤ 2 * n + 2 by omega)
  change (monicReductionCircuit.{u} n).constantBits ≤ _
  simp only [monicReductionCircuit, Circuit.constantBits, Nat.zero_add,
    Nat.add_zero, preparedRemainder_constantBits]
  have hi' := Nat.mul_le_mul_left (240 * n)
    (show Nat.log 2 (n + 1) + 3 ≤ Nat.log 2 (2 * n + 2) + 3 by omega)
  have hm' := Nat.mul_le_mul_left (30 * n)
    (show Nat.log 2 (2 * n) + 1 ≤ Nat.log 2 (2 * n + 2) + 3 by omega)
  nlinarith
end DivisionFree.PolynomialArithmetic
end
section
namespace DivisionFree.PolynomialArithmetic
universe u
noncomputable def preparedQuotientProduct (n : ℕ) :
    Circuit ((Fin n ⊕ Fin n) ⊕ (Bool × Fin n)) (Fin n) :=
  .comp
    (.pair (.wire Sum.inl)
      (.comp (.wire Sum.inr) (fastFullMultiplier.{u} n).circuit))
    (preparedRemainder.{u} n)
theorem preparedQuotientProduct_correct {R : Type u} [CommRing R]
    (n : ℕ) (a v : Fin n → R) (x : Bool × Fin n → R)
    (hv : (Polynomial.X : Polynomial R) ^ n ∣
      1 - Polynomial.reflect n (monicPolynomial n a) * vectorPolynomial n v) :
    vectorPolynomial n ((preparedQuotientProduct.{u} n).eval
        (Sum.elim (Sum.elim a v) x)) =
      (vectorPolynomial n (fun i => x (false, i)) *
        vectorPolynomial n (fun i => x (true, i))) %ₘ monicPolynomial n a := by
  simp only [preparedQuotientProduct, Circuit.eval_comp_function,
    Circuit.eval_pair_function, Circuit.eval_wire_function]
  change vectorPolynomial n ((preparedRemainder.{u} n).eval
      (Sum.elim (Sum.elim a v) ((fastFullMultiplier.{u} n).circuit.eval x))) = _
  rw [preparedRemainder_correct n a v
    ((fastFullMultiplier.{u} n).circuit.eval x) hv,
    fastFullMultiplier_correct n x]
theorem preparedQuotientProduct_cost (n : ℕ) :
    (preparedQuotientProduct.{u} n).cost =
      3 * (fastFullMultiplier.{u} n).cost + 2 * n := by
  simp [preparedQuotientProduct, preparedRemainder_cost, fastMultiplier,
    Multiplier.cost, FullMultiplier.truncate, FullMultiplier.cost,
    Circuit.comp_cost, Circuit.pair_cost, Circuit.wire_cost]
  omega
theorem preparedQuotientProduct_constantBits (n : ℕ) :
    (preparedQuotientProduct.{u} n).constantBits =
      3 * (fastFullMultiplier.{u} n).circuit.constantBits := by
  simp [preparedQuotientProduct, preparedRemainder_constantBits,
    fastMultiplier, FullMultiplier.truncate_constantBits, Circuit.constantBits]
  omega
noncomputable def quotientProductCircuit (n : ℕ) :
    Circuit (Fin n ⊕ (Bool × Fin n)) (Fin n) :=
  .comp
    (.pair
      (.comp (.wire Sum.inl) (monicPrepare.{u} n))
      (.wire Sum.inr))
    (preparedQuotientProduct.{u} n)
theorem quotientProductCircuit_correct {R : Type u} [CommRing R]
    (n : ℕ) (a : Fin n → R) (x : Bool × Fin n → R) :
    vectorPolynomial n ((quotientProductCircuit.{u} n).eval (Sum.elim a x)) =
      (vectorPolynomial n (fun i => x (false, i)) *
        vectorPolynomial n (fun i => x (true, i))) %ₘ monicPolynomial n a := by
  simp only [quotientProductCircuit, Circuit.eval_comp_function,
    Circuit.eval_pair_function, Circuit.eval_wire_function]
  have hmod : (fun o : Fin n => Sum.elim a x (Sum.inl o)) = a := by
    funext i
    rfl
  have hx : (fun o : Bool × Fin n => Sum.elim a x (Sum.inr o)) = x := by
    funext j
    rfl
  rw [hmod, hx]
  let v : Fin n → R := (fastSeriesInverse.{u} n).circuit.eval
    ((reverseMonicPrefix n).eval a)
  have hv : (Polynomial.X : Polynomial R) ^ n ∣
      1 - Polynomial.reflect n (monicPolynomial n a) * vectorPolynomial n v := by
    have h := monicPrepare_inverse n a
    rw [monicPrepare_eval] at h
    simpa [v] using h
  rw [monicPrepare_eval]
  exact preparedQuotientProduct_correct n a v x hv
theorem quotientProductCircuit_cost (n : ℕ) :
    (quotientProductCircuit.{u} n).cost =
      (fastSeriesInverse.{u} n).cost +
        3 * (fastFullMultiplier.{u} n).cost + 2 * n := by
  simp [quotientProductCircuit, monicPrepare_cost,
    preparedQuotientProduct_cost, Circuit.comp_cost, Circuit.pair_cost,
    Circuit.wire_cost]
  ring
end DivisionFree.PolynomialArithmetic
end
section
namespace DivisionFree.PolynomialArithmetic
universe u
private def newtonCantorWeight (k : ℕ) : ℕ :=
  (k + 2) * (Nat.log 2 (k + 2) + 2)
private theorem newtonCantorWeight_mono (k : ℕ) :
    newtonCantorWeight k ≤ newtonCantorWeight (k + 1) := by
  unfold newtonCantorWeight
  have hlog := Nat.log_mono_right (b := 2) (show k + 2 ≤ k + 3 by omega)
  exact Nat.mul_le_mul (by omega) (Nat.add_le_add_right hlog 2)
private theorem inversePowerCircuit_cantor_step_le (k : ℕ) :
    (inversePowerCircuit.{u} (k + 1)).cost ≤
      (inversePowerCircuit.{u} k).cost +
        1787 * 2 ^ (k + 1) * (k + 3) * (Nat.log 2 (k + 3) + 2) := by
  rw [inversePowerCircuit_step_cost]
  have hm := fastMultiplier_cantor_cost_le (2 ^ (k + 1))
  have hlog : Nat.log 2 (2 * 2 ^ (k + 1)) = k + 2 := by
    rw [← pow_succ', Nat.log_pow (by decide)]
  rw [hlog] at hm
  have hs := twoMinus_cost_le (2 ^ (k + 1))
  have hweight : 2 ≤ (k + 3) * (Nat.log 2 (k + 3) + 2) := by
    have h := Nat.mul_le_mul (show 1 ≤ k + 3 by omega)
      (show 2 ≤ Nat.log 2 (k + 3) + 2 by omega)
    simpa using h
  nlinarith
private theorem inversePowerCircuit_cantor_cost_le_weight (k : ℕ) :
    (inversePowerCircuit.{u} k).cost ≤
      3574 * 2 ^ k * newtonCantorWeight k := by
  induction k with
  | zero =>
      rw [inversePowerCircuit_base_cost]
      norm_num [newtonCantorWeight]
  | succ k ih =>
      have hstep := inversePowerCircuit_cantor_step_le k
      have hmono := newtonCantorWeight_mono k
      have hterm := Nat.mul_le_mul_left (3574 * 2 ^ k) hmono
      calc
        (inversePowerCircuit.{u} (k + 1)).cost ≤
            (inversePowerCircuit.{u} k).cost +
              1787 * 2 ^ (k + 1) * (k + 3) * (Nat.log 2 (k + 3) + 2) := hstep
        _ ≤ 3574 * 2 ^ k * newtonCantorWeight k +
              1787 * 2 ^ (k + 1) * newtonCantorWeight (k + 1) := by
          apply Nat.add_le_add
          · exact ih
          · rw [newtonCantorWeight]
            have hk : k + 3 = k + 1 + 2 := by omega
            rw [hk]
            ring_nf
            exact le_rfl
        _ ≤ 3574 * 2 ^ (k + 1) * newtonCantorWeight (k + 1) := by
          rw [pow_succ]
          nlinarith [hterm]
theorem inversePowerCircuit_cantor_cost_le (k : ℕ) :
    (inversePowerCircuit.{u} k).cost ≤
      3574 * 2 ^ k * (k + 2) * (Nat.log 2 (k + 2) + 2) := by
  simpa [newtonCantorWeight, Nat.mul_assoc] using inversePowerCircuit_cantor_cost_le_weight k
private theorem newtonCantorWeight_padding_le {n : ℕ} (hn : 1 ≤ n) :
    2 ^ Nat.clog 2 n * newtonCantorWeight (Nat.clog 2 n) ≤
      2 * n * (Nat.log 2 (n + 1) + 3) *
        (Nat.log 2 (Nat.log 2 (n + 1) + 3) + 2) := by
  have hpad := (dyadicPadding_bounds hn).2
  have hlev := dyadicPadding_levels_bound hn
  have hk : Nat.clog 2 n + 2 ≤ Nat.log 2 (n + 1) + 3 := by omega
  have hlog := Nat.log_mono_right (b := 2) hk
  have hw : newtonCantorWeight (Nat.clog 2 n) ≤
      (Nat.log 2 (n + 1) + 3) *
        (Nat.log 2 (Nat.log 2 (n + 1) + 3) + 2) := by
    unfold newtonCantorWeight
    exact Nat.mul_le_mul hk (by omega)
  calc
    _ ≤ (2 * n) * ((Nat.log 2 (n + 1) + 3) *
          (Nat.log 2 (Nat.log 2 (n + 1) + 3) + 2)) := Nat.mul_le_mul hpad hw
    _ = _ := by ring
theorem seriesInverseCircuit_cantor_cost_le (n : ℕ) :
    (seriesInverseCircuit.{u} n).cost ≤
      7148 * n * (Nat.log 2 (n + 1) + 3) *
        (Nat.log 2 (Nat.log 2 (n + 1) + 3) + 2) := by
  by_cases hn : n = 0
  · simp [seriesInverseCircuit, hn]
  · have hnpos : 1 ≤ n := by omega
    simp only [seriesInverseCircuit, if_neg hn, Circuit.comp_cost, resize_cost,
      Nat.add_zero, Nat.zero_add]
    have hC := inversePowerCircuit_cantor_cost_le_weight (Nat.clog 2 n)
    have hpad := newtonCantorWeight_padding_le hnpos
    calc
      (inversePowerCircuit.{u} (Nat.clog 2 n)).cost ≤
          3574 * 2 ^ Nat.clog 2 n * newtonCantorWeight (Nat.clog 2 n) := hC
    _ ≤ 3574 * (2 * n * (Nat.log 2 (n + 1) + 3) *
            (Nat.log 2 (Nat.log 2 (n + 1) + 3) + 2)) := by
          simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 3574 hpad
      _ = _ := by ring
theorem fastSeriesInverse_cantor_cost_le (n : ℕ) :
    (fastSeriesInverse.{u} n).cost ≤
      7148 * n * (Nat.log 2 (n + 1) + 3) *
        (Nat.log 2 (Nat.log 2 (n + 1) + 3) + 2) := by
  simpa [fastSeriesInverse, NormalizedSeriesInverse.cost] using
    seriesInverseCircuit_cantor_cost_le n
private theorem newtonCantor_weight_le {a b : ℕ} (hab : a ≤ b) :
    a * (Nat.log 2 a + 2) ≤ b * (Nat.log 2 b + 2) := by
  apply Nat.mul_le_mul hab
  have hlog := Nat.log_mono_right (b := 2) hab
  omega
theorem fastMonicReduction_cantor_cost_le (n : ℕ) :
    (fastMonicReduction.{u} n).cost ≤
      8935 * n * (Nat.log 2 (2 * n + 2) + 3) *
        (Nat.log 2 (Nat.log 2 (2 * n + 2) + 3) + 2) := by
  let A := Nat.log 2 (2 * n + 2) + 3
  let L := Nat.log 2 (2 * n) + 1
  have hseries := seriesInverseCircuit_cantor_cost_le n
  have hmult := fastMultiplier_cantor_cost_le n
  have hA : Nat.log 2 (n + 1) + 3 ≤ A := by
    have hlog := Nat.log_mono_right (b := 2) (show n + 1 ≤ 2 * n + 2 by omega)
    dsimp [A]
    omega
  have hL : L ≤ A := by
    have hlog := Nat.log_mono_right (b := 2) (show 2 * n ≤ 2 * n + 2 by omega)
    dsimp [L, A]
    omega
  have hseriesWeight := newtonCantor_weight_le hA
  have hmultWeight := newtonCantor_weight_le hL
  have hApos : 1 ≤ A := by dsimp [A]; omega
  have hfactor : 2 ≤ A * (Nat.log 2 A + 2) := by
    have h := Nat.mul_le_mul hApos (show 2 ≤ Nat.log 2 A + 2 by omega)
    simpa using h
  change (monicReductionCircuit.{u} n).cost ≤ _
  rw [monicReductionCircuit_cost]
  have hSeries' : (seriesInverseCircuit.{u} n).cost ≤
      7148 * n * (A * (Nat.log 2 A + 2)) := by
    calc
      _ ≤ 7148 * n * ((Nat.log 2 (n + 1) + 3) *
          (Nat.log 2 (Nat.log 2 (n + 1) + 3) + 2)) := by
        simpa [Nat.mul_assoc] using hseries
      _ ≤ _ := Nat.mul_le_mul_left (7148 * n) hseriesWeight
  have hMult' : (fastMultiplier.{u} n).cost ≤
      893 * n * (A * (Nat.log 2 A + 2)) := by
    calc
      _ ≤ 893 * n * (L * (Nat.log 2 L + 2)) := by
        simpa [L, Nat.mul_assoc] using hmult
      _ ≤ _ := Nat.mul_le_mul_left (893 * n) hmultWeight
  have hSeriesFast' : (fastSeriesInverse.{u} n).cost ≤
      7148 * n * (A * (Nat.log 2 A + 2)) := by
    simpa [fastSeriesInverse, NormalizedSeriesInverse.cost] using hSeries'
  have hbound : (fastSeriesInverse.{u} n).cost +
      2 * (fastMultiplier.{u} n).cost + 2 * n ≤
      8935 * n * (A * (Nat.log 2 A + 2)) := by
    nlinarith [hSeriesFast', Nat.mul_le_mul_left n hfactor]
  simpa [A, Nat.mul_assoc] using hbound
end DivisionFree.PolynomialArithmetic
end
section
namespace DivisionFree
open PolynomialArithmetic
open scoped BigOperators
universe u
theorem truncatedLiftAux_cost {I O : Type} (q : ℕ) (C : Circuit I O)
    (fO : Fintype O) :
    (truncatedLiftAux.{u} q fO C).cost =
      q * (C.additions + C.negations) + (fastMultiplier.{u} q).cost * C.multiplications := by
  classical
  induction C with
  | wire s => simp [truncatedLiftAux, Circuit.additions, Circuit.negations, Circuit.multiplications]
  | zero => simp [truncatedLiftAux, Circuit.additions, Circuit.negations, Circuit.multiplications]
  | integer z =>
    simp [truncatedLiftAux, Circuit.additions, Circuit.negations, Circuit.multiplications]
  | add =>
    simp [truncatedLiftAux, Circuit.truncatedLift_add_cost,
      Circuit.additions, Circuit.negations, Circuit.multiplications]
  | neg =>
    simp [truncatedLiftAux, Circuit.truncatedLift_neg_cost,
      Circuit.additions, Circuit.negations, Circuit.multiplications]
  | mul =>
    simp [truncatedLiftAux, Circuit.truncatedLift_mul_cost,
      Circuit.additions, Circuit.negations, Circuit.multiplications]
  | comp first second ihf ihs =>
    simp only [truncatedLiftAux, Circuit.comp_cost, ihf, ihs,
      Circuit.additions, Circuit.negations, Circuit.multiplications]
    ring
  | pair left right ihl ihr =>
    simp only [truncatedLiftAux, Circuit.comp_cost, Circuit.pair_cost,
      Circuit.wire_cost, Nat.add_zero, ihl, ihr,
      Circuit.additions, Circuit.negations, Circuit.multiplications]
    ring
  | @bundle I J O inst branches ih =>
    by_cases hj : Nonempty J
    · simp only [truncatedLiftAux, dif_pos hj, Circuit.comp_cost, Circuit.bundle_cost,
        Circuit.wire_cost, Nat.add_zero, ih,
        Circuit.additions, Circuit.negations, Circuit.multiplications,
        Nat.mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    · letI : IsEmpty J := not_nonempty_iff.mp hj
      simp [truncatedLiftAux, hj, Circuit.additions, Circuit.negations, Circuit.multiplications]
theorem truncatedLift_cost {I O : Type} [Fintype O] (q : ℕ) (C : Circuit I O) :
    (truncatedLift.{u} q C).cost =
      q * (C.additions + C.negations) + (fastMultiplier.{u} q).cost * C.multiplications :=
  truncatedLiftAux_cost q C inferInstance
theorem truncatedLift_cost_le {I O : Type} [Fintype O] (q : ℕ) (C : Circuit I O) :
    (truncatedLift.{u} q C).cost ≤ (q + (fastMultiplier.{u} q).cost) * C.cost := by
  rw [truncatedLift_cost, Circuit.cost]
  nlinarith [Nat.zero_le (q*C.multiplications),
    Nat.zero_le ((fastMultiplier.{u} q).cost * (C.additions+C.negations))]
theorem truncatedLiftAux_constantBits {I O : Type} (q : ℕ) (C : Circuit I O)
    (fO : Fintype O) :
    (truncatedLiftAux.{u} q fO C).constantBits = C.constantBits +
      (fastMultiplier.{u} q).circuit.constantBits * C.multiplications := by
  classical
  induction C with
  | wire s => simp [truncatedLiftAux, Circuit.constantBits, Circuit.multiplications]
  | zero => simp [truncatedLiftAux, Circuit.constantBits, Circuit.multiplications]
  | integer z => simp [truncatedLiftAux, Circuit.constantBits, Circuit.multiplications]
  | add =>
    simp [truncatedLiftAux, Circuit.truncatedLiftAdd, Circuit.constantBits, Circuit.multiplications]
  | neg =>
    simp [truncatedLiftAux, Circuit.truncatedLiftNeg, Circuit.constantBits, Circuit.multiplications]
  | mul =>
    simp [truncatedLiftAux, Circuit.truncatedLiftMul, Circuit.constantBits, Circuit.multiplications]
  | comp first second ihf ihs =>
    simp only [truncatedLiftAux, Circuit.comp_constantBits, ihf, ihs,
      Circuit.constantBits, Circuit.multiplications]
    ring
  | pair left right ihl ihr =>
    simp only [truncatedLiftAux, Circuit.comp_constantBits,
      Circuit.constantBits, Nat.add_zero, ihl, ihr, Circuit.multiplications]
    ring
  | @bundle I J O inst branches ih =>
    by_cases hj : Nonempty J
    · simp only [truncatedLiftAux, dif_pos hj, Circuit.comp_constantBits,
        Circuit.constantBits, Nat.add_zero, ih,
        Circuit.multiplications, Finset.sum_add_distrib, Finset.mul_sum]
    · letI : IsEmpty J := not_nonempty_iff.mp hj
      simp [truncatedLiftAux, hj, Circuit.constantBits, Circuit.multiplications]
theorem truncatedLift_constantBits {I O : Type} [Fintype O] (q : ℕ) (C : Circuit I O) :
    (truncatedLift.{u} q C).constantBits = C.constantBits +
      (fastMultiplier.{u} q).circuit.constantBits * C.multiplications :=
  truncatedLiftAux_constantBits q C inferInstance
end DivisionFree
end
section
namespace DivisionFree.PolynomialArithmetic
universe u
theorem twoMinus_multiplications (n : ℕ) : (twoMinus n).multiplications = 0 := by
  classical
  unfold twoMinus
  simp only [Circuit.comp_multiplications, Circuit.bundle_multiplications,
    Circuit.wire_multiplications]
  rw [Nat.add_zero]
  apply Finset.sum_eq_zero
  intro i hi
  by_cases h : i.val = 0 <;> simp [h]
theorem newtonStepCircuit_multiplications {n : ℕ} (A : Multiplier.{u} n) :
    (newtonStepCircuit A).multiplications = 2 * A.circuit.multiplications := by
  simp [newtonStepCircuit, twoMinus_multiplications]
  omega
theorem fastMultiplier_multiplications_le (n : ℕ) :
    (fastMultiplier.{u} n).circuit.multiplications ≤
      390 * n * (Nat.log 2 (2 * n) + 1) := by
  have h := fastFullMultiplier_multiplications_le.{u} n
  simpa [fastMultiplier, FullMultiplier.truncate, Circuit.comp_multiplications] using h
theorem quotientFromInverse_multiplications (n : ℕ) :
    (quotientFromInverse.{u} n).multiplications =
      (fastMultiplier.{u} n).circuit.multiplications := by
  simp [quotientFromInverse, highReverse, reverseVector,
    Circuit.comp_multiplications]
theorem vectorSub_multiplications (n : ℕ) : (vectorSub n).multiplications = 0 := by
  classical
  simp [vectorSub, Circuit.multiplications]
theorem preparedRemainder_multiplications (n : ℕ) :
    (preparedRemainder.{u} n).multiplications =
      2 * (fastMultiplier.{u} n).circuit.multiplications := by
  simp [preparedRemainder, quotientFromInverse_multiplications,
    vectorSub_multiplications, Circuit.comp_multiplications]
  omega
theorem monicPrepare_multiplications (n : ℕ) :
    (monicPrepare.{u} n).multiplications =
      (fastSeriesInverse.{u} n).circuit.multiplications := by
  simp [monicPrepare, reverseMonicPrefix_multiplications,
    Circuit.comp_multiplications]
theorem monicReductionCircuit_multiplications (n : ℕ) :
    (monicReductionCircuit.{u} n).multiplications =
      (fastSeriesInverse.{u} n).circuit.multiplications +
        2 * (fastMultiplier.{u} n).circuit.multiplications := by
  simp [monicReductionCircuit, monicPrepare_multiplications,
    preparedRemainder_multiplications, Circuit.comp_multiplications]
@[simp] theorem inversePowerCircuit_base_multiplications :
    (inversePowerCircuit.{u} 0).multiplications = 0 := by
  simp [inversePowerCircuit]
theorem inversePowerCircuit_step_multiplications (k : ℕ) :
    (inversePowerCircuit.{u} (k + 1)).multiplications =
      (inversePowerCircuit.{u} k).multiplications +
        2 * (fastMultiplier.{u} (2 ^ (k + 1))).circuit.multiplications := by
  simp only [inversePowerCircuit, Circuit.comp_multiplications,
    Circuit.pair_multiplications, Circuit.wire_multiplications,
    resize_multiplications, newtonStepCircuit_multiplications]
  omega
theorem inversePowerCircuit_multiplications_le (k : ℕ) :
    (inversePowerCircuit.{u} k).multiplications ≤ 1560 * 2 ^ k * (k + 2) := by
  induction k with
  | zero => norm_num [inversePowerCircuit_base_multiplications]
  | succ k ih =>
      rw [inversePowerCircuit_step_multiplications]
      have hm := fastMultiplier_multiplications_le (2 ^ (k + 1))
      have hlog : Nat.log 2 (2 * 2 ^ (k + 1)) = k + 2 := by
        rw [← pow_succ', Nat.log_pow (by decide)]
      rw [hlog] at hm
      calc
        _ ≤ 1560 * 2 ^ k * (k + 2) +
            2 * (390 * 2 ^ (k + 1) * (k + 3)) := by
          exact Nat.add_le_add ih (Nat.mul_le_mul_left 2 hm)
        _ ≤ 1560 * 2 ^ (k + 1) * (k + 3) := by
          rw [pow_succ]
          nlinarith [Nat.one_le_pow k 2 (by decide : 0 < 2)]
theorem fastSeriesInverse_cantor_multiplications_le (n : ℕ) :
    (fastSeriesInverse.{u} n).circuit.multiplications ≤
      3120 * n * (Nat.log 2 (n + 1) + 3) := by
  by_cases hn : n = 0
  · simp [fastSeriesInverse, seriesInverseCircuit, hn]
  · have hnpos : 1 ≤ n := by omega
    have hpad := (dyadicPadding_bounds hnpos).2
    have hlev := dyadicPadding_levels_bound hnpos
    have hrec := inversePowerCircuit_multiplications_le (Nat.clog 2 n)
    have hsize : 2 ^ Nat.clog 2 n * (Nat.clog 2 n + 2) ≤
        (2 * n) * (Nat.log 2 (n + 1) + 3) := by
      exact Nat.mul_le_mul hpad (by omega)
    have heq : (fastSeriesInverse.{u} n).circuit.multiplications =
        (inversePowerCircuit.{u} (Nat.clog 2 n)).multiplications := by
      simp [fastSeriesInverse, seriesInverseCircuit, hn, resize_multiplications]
    rw [heq]
    calc
      _ ≤ 1560 * 2 ^ Nat.clog 2 n * (Nat.clog 2 n + 2) := hrec
      _ ≤ 1560 * ((2 * n) * (Nat.log 2 (n + 1) + 3)) := by
        calc
          _ = 1560 * (2 ^ Nat.clog 2 n * (Nat.clog 2 n + 2)) := by ring
          _ ≤ 1560 * ((2 * n) * (Nat.log 2 (n + 1) + 3)) :=
            Nat.mul_le_mul_left 1560 hsize
      _ = 3120 * n * (Nat.log 2 (n + 1) + 3) := by ring
theorem fastMonicReduction_cantor_multiplications_le (n : ℕ) :
    (fastMonicReduction.{u} n).circuit.multiplications ≤
      3900 * n * (Nat.log 2 (2 * n + 2) + 3) := by
  have hi := fastSeriesInverse_cantor_multiplications_le.{u} n
  have hm := fastMultiplier_multiplications_le n
  have hlog₁ : Nat.log 2 (n + 1) ≤ Nat.log 2 (2 * n + 2) :=
    Nat.log_mono_right (by omega)
  have hlog₂ : Nat.log 2 (2 * n) ≤ Nat.log 2 (2 * n + 2) :=
    Nat.log_mono_right (by omega)
  change (monicReductionCircuit.{u} n).multiplications ≤ _
  rw [monicReductionCircuit_multiplications]
  have hseries : (fastSeriesInverse.{u} n).circuit.multiplications ≤
      3120 * n * (Nat.log 2 (2 * n + 2) + 3) := by
    exact hi.trans (Nat.mul_le_mul_left (3120 * n) (by omega))
  have hmult : (fastMultiplier.{u} n).circuit.multiplications ≤
      390 * n * (Nat.log 2 (2 * n + 2) + 3) := by
    exact hm.trans (Nat.mul_le_mul_left (390 * n) (by omega))
  nlinarith
end DivisionFree.PolynomialArithmetic
end
section
namespace DivisionFree.PolynomialArithmetic
open DivisionFree
open DivisionFree.Circuit
universe u
private theorem vectorPolynomial_scale {R : Type*} [CommRing R]
    (k : ℕ) (r : R) (x : Fin k → R) :
    vectorPolynomial k (fun i => r * x i) = Polynomial.C r * vectorPolynomial k x := by
  classical
  apply Polynomial.ext
  intro i
  by_cases hi : i < k
  · rw [vectorPolynomial_coeff_of_lt k i _ hi,
      Polynomial.coeff_C_mul, vectorPolynomial_coeff_of_lt k i x hi]
  · have hki : k ≤ i := Nat.le_of_not_gt hi
    rw [vectorPolynomial_coeff_eq_zero_of_ge k i _ hki,
      Polynomial.coeff_C_mul, vectorPolynomial_coeff_eq_zero_of_ge k i x hki]
    simp
theorem monicReductionCircuit_rightHomogeneous (n : ℕ) :
    Circuit.RightHomogeneous.{u} (monicReductionCircuit.{u} n) := by
  intro R _ a r h
  apply vectorPolynomial_injective n
  have hscaled := monicReductionCircuit_correct (R := R) n a (fun i => r * h i)
  have hbase := monicReductionCircuit_correct (R := R) n a h
  have hinput : vectorPolynomial (2 * n) (fun i => r * h i) =
      r • vectorPolynomial (2 * n) h := by
    rw [vectorPolynomial_scale, Polynomial.smul_eq_C_mul]
  calc
    vectorPolynomial n
        ((monicReductionCircuit.{u} n).eval (Sum.elim a (fun i => r * h i))) =
        vectorPolynomial (2 * n) (fun i => r * h i) %ₘ monicPolynomial n a := hscaled
    _ = r • (vectorPolynomial (2 * n) h %ₘ monicPolynomial n a) := by
      rw [hinput]
      exact (Polynomial.modByMonicHom (monicPolynomial n a)).map_smul r _
    _ = r • vectorPolynomial n
          ((monicReductionCircuit.{u} n).eval (Sum.elim a h)) := by rw [hbase]
    _ = vectorPolynomial n (fun i =>
          r * (monicReductionCircuit.{u} n).eval (Sum.elim a h) i) := by
      rw [vectorPolynomial_scale, Polynomial.smul_eq_C_mul]
noncomputable def monicReductionParameterPreparation (n : ℕ) :
    Circuit (Fin n) (Fin (Fintype.card (monicReductionCircuit.{u} n).Tape)) :=
  Circuit.parameterPreparation.{u} (monicReductionCircuit.{u} n)
noncomputable def monicReductionLinearizedProgram (n : ℕ) :
    LinearStraightLine.Program (Fintype.card (monicReductionCircuit.{u} n).Tape)
      (2 * n) n :=
  Circuit.linearizedProgram.{u} (monicReductionCircuit.{u} n)
noncomputable def monicReductionPreparedForward (n : ℕ) :
    Circuit (Fin n ⊕ Fin (2 * n)) (Fin n) :=
  Circuit.preparedForward.{u} (monicReductionCircuit.{u} n)
noncomputable def monicReductionPreparedTranspose (n : ℕ) :
    Circuit (Fin n ⊕ Fin n) (Fin (2 * n)) :=
  Circuit.preparedTranspose.{u} (monicReductionCircuit.{u} n)
theorem monicReductionParameterPreparation_eval {R : Type u} [Ring R]
    (n : ℕ) (a : Fin n → R) (j : Fin (Fintype.card (monicReductionCircuit.{u} n).Tape)) :
    (monicReductionParameterPreparation.{u} n).eval a j =
      (monicReductionCircuit.{u} n).tapeValues
        (Sum.elim a (fun _ => 0)) ((Fintype.equivFin (monicReductionCircuit.{u} n).Tape).symm j) :=
  Circuit.parameterPreparation_eval (monicReductionCircuit.{u} n) a j
theorem monicReductionLinearizedProgram_correct {R : Type u} [CommRing R]
    (n : ℕ) (a : Fin n → R) (h : Fin (2 * n) → R) :
    (monicReductionLinearizedProgram.{u} n).eval
        ((monicReductionParameterPreparation.{u} n).eval a) h =
      (monicReductionCircuit.{u} n).eval (Sum.elim a h) :=
  Circuit.linearizedProgram_correct (monicReductionCircuit.{u} n)
    (monicReductionCircuit_rightHomogeneous n) a h
theorem monicReductionLinearizedProgram_polynomial_correct {R : Type u} [CommRing R]
    (n : ℕ) (a : Fin n → R) (h : Fin (2 * n) → R) :
    vectorPolynomial n ((monicReductionLinearizedProgram.{u} n).eval
      ((monicReductionParameterPreparation.{u} n).eval a) h) =
      vectorPolynomial (2 * n) h %ₘ monicPolynomial n a := by
  rw [monicReductionLinearizedProgram_correct]
  exact monicReductionCircuit_correct n a h
theorem monicReductionPreparedForward_correct {R : Type u} [CommRing R]
    (n : ℕ) (a : Fin n → R) (h : Fin (2 * n) → R) :
    (monicReductionPreparedForward.{u} n).eval (Sum.elim a h) =
      (monicReductionCircuit.{u} n).eval (Sum.elim a h) :=
  Circuit.preparedForward_correct (monicReductionCircuit.{u} n)
    (monicReductionCircuit_rightHomogeneous n) a h
theorem monicReductionPreparedForward_polynomial_correct {R : Type u} [CommRing R]
    (n : ℕ) (a : Fin n → R) (h : Fin (2 * n) → R) :
    vectorPolynomial n ((monicReductionPreparedForward.{u} n).eval (Sum.elim a h)) =
      vectorPolynomial (2 * n) h %ₘ monicPolynomial n a := by
  rw [monicReductionPreparedForward_correct]
  exact monicReductionCircuit_correct n a h
theorem monicReductionPreparedTranspose_adjoint {R : Type u} [CommRing R]
    (n : ℕ) (a : Fin n → R) (h : Fin (2 * n) → R) (y : Fin n → R) :
    (monicReductionCircuit.{u} n).eval (Sum.elim a h) ⬝ᵥ y =
      h ⬝ᵥ (monicReductionPreparedTranspose.{u} n).eval (Sum.elim a y) :=
  Circuit.preparedTranspose_adjoint (monicReductionCircuit.{u} n)
    (monicReductionCircuit_rightHomogeneous n) a h y
theorem monicReductionParameterPreparation_cost (n : ℕ) :
    (monicReductionParameterPreparation.{u} n).cost =
      (fastMonicReduction.{u} n).cost := by
  change (Circuit.parameterPreparation.{u} (monicReductionCircuit.{u} n)).cost = _
  rw [Circuit.parameterPreparation_cost]
  rfl
theorem monicReductionParameterPreparation_constantBits (n : ℕ) :
    (monicReductionParameterPreparation.{u} n).constantBits =
      (fastMonicReduction.{u} n).circuit.constantBits := by
  change (Circuit.parameterPreparation.{u} (monicReductionCircuit.{u} n)).constantBits = _
  rw [Circuit.parameterPreparation_constantBits]
  rfl
theorem monicReductionPreparedForward_cost_le (n : ℕ) :
    (monicReductionPreparedForward.{u} n).cost ≤
      4 * (fastMonicReduction.{u} n).cost := by
  change (Circuit.preparedForward.{u} (monicReductionCircuit.{u} n)).cost ≤
    4 * (monicReductionCircuit.{u} n).cost
  exact Circuit.preparedForward_cost_le (monicReductionCircuit.{u} n)
theorem monicReductionPreparedTranspose_cost_le (n : ℕ) :
    (monicReductionPreparedTranspose.{u} n).cost ≤
      7 * (fastMonicReduction.{u} n).cost + n := by
  change (Circuit.preparedTranspose.{u} (monicReductionCircuit.{u} n)).cost ≤
    7 * (monicReductionCircuit.{u} n).cost + n
  exact Circuit.preparedTranspose_cost_le (monicReductionCircuit.{u} n)
theorem monicReductionPreparedForward_cost_refined (n : ℕ) :
    (monicReductionPreparedForward.{u} n).cost =
      2 * (fastMonicReduction.{u} n).cost +
        2 * (fastMonicReduction.{u} n).circuit.multiplications := by
  simp only [monicReductionPreparedForward, Circuit.preparedForward,
    Circuit.comp_cost, Circuit.pair_cost, Circuit.wire_cost, Nat.zero_add,
    Nat.add_zero, Circuit.parameterPreparation_cost,
    LinearStraightLine.Program.compile_cost, Circuit.linearizedProgram_cost]
  change _ = 2 * (monicReductionCircuit.{u} n).cost +
    2 * (monicReductionCircuit.{u} n).multiplications
  unfold Circuit.cost
  omega
theorem monicReductionPreparedTranspose_cost_refined (n : ℕ) :
    (monicReductionPreparedTranspose.{u} n).cost ≤
      3 * (fastMonicReduction.{u} n).cost +
        4 * (fastMonicReduction.{u} n).circuit.multiplications + n := by
  have ht := (Circuit.linearizedProgram.{u} (monicReductionCircuit.{u} n)).transposeCircuit_cost
  rw [Circuit.linearizedProgram_cost] at ht
  simp only [monicReductionPreparedTranspose, Circuit.preparedTranspose,
    Circuit.comp_cost, Circuit.pair_cost, Circuit.wire_cost, Nat.zero_add,
    Nat.add_zero, Circuit.parameterPreparation_cost]
  change _ ≤ 3 * (monicReductionCircuit.{u} n).cost +
    4 * (monicReductionCircuit.{u} n).multiplications + n
  unfold Circuit.cost at ht ⊢
  omega
private theorem monic_log_scale_four (n : ℕ) :
    4 * (n * (Nat.log 2 (2 * n + 2) + 3)) ≤
      (n * (Nat.log 2 (2 * n + 2) + 3)) *
        (Nat.log 2 (Nat.log 2 (2 * n + 2) + 3) + 2) := by
  have hfirst : 0 < Nat.log 2 (2 * n + 2) := Nat.log_pos (by omega) (by omega)
  have hsecond : 2 ≤ Nat.log 2 (Nat.log 2 (2 * n + 2) + 3) :=
    Nat.le_log_of_pow_le (by omega) (by norm_num; omega)
  simpa only [Nat.mul_comm 4] using
    (Nat.mul_le_mul_left (n * (Nat.log 2 (2 * n + 2) + 3))
      (show 4 ≤ Nat.log 2 (Nat.log 2 (2 * n + 2) + 3) + 2 by omega))
theorem monicReductionPreparedForward_cantor_cost_le (n : ℕ) :
    (monicReductionPreparedForward.{u} n).cost ≤
      19820 * n * (Nat.log 2 (2 * n + 2) + 3) *
        (Nat.log 2 (Nat.log 2 (2 * n + 2) + 3) + 2) := by
  have h := monicReductionPreparedForward_cost_refined.{u} n
  have hc := fastMonicReduction_cantor_cost_le.{u} n
  have hm := fastMonicReduction_cantor_multiplications_le.{u} n
  have hscale := monic_log_scale_four n
  nlinarith
theorem monicReductionPreparedTranspose_cantor_cost_le (n : ℕ) :
    (monicReductionPreparedTranspose.{u} n).cost ≤
      30705 * n * (Nat.log 2 (2 * n + 2) + 3) *
        (Nat.log 2 (Nat.log 2 (2 * n + 2) + 3) + 2) + n := by
  have h := monicReductionPreparedTranspose_cost_refined.{u} n
  have hc := fastMonicReduction_cantor_cost_le.{u} n
  have hm := fastMonicReduction_cantor_multiplications_le.{u} n
  have hscale := monic_log_scale_four n
  nlinarith
theorem monicReductionPreparedForward_constantBits_le (n : ℕ) :
    (monicReductionPreparedForward.{u} n).constantBits ≤
      300 * n * (Nat.log 2 (2 * n + 2) + 3) + 2 := by
  change (Circuit.preparedForward.{u} (monicReductionCircuit.{u} n)).constantBits ≤ _
  rw [Circuit.preparedForward_constantBits]
  exact fastMonicReduction_constantBits_le n
theorem monicReductionPreparedTranspose_constantBits_le (n : ℕ) :
    (monicReductionPreparedTranspose.{u} n).constantBits ≤
      300 * n * (Nat.log 2 (2 * n + 2) + 3) + 2 := by
  change (Circuit.preparedTranspose.{u} (monicReductionCircuit.{u} n)).constantBits ≤ _
  rw [Circuit.preparedTranspose_constantBits]
  exact fastMonicReduction_constantBits_le n
theorem monicReductionParameterPreparation_multiplications (n : ℕ) :
    (monicReductionParameterPreparation.{u} n).multiplications =
      (monicReductionCircuit.{u} n).multiplications :=
  Circuit.parameterPreparation_multiplications (monicReductionCircuit.{u} n)
theorem monicReductionLinearizedProgram_multiplications (n : ℕ) :
    (monicReductionLinearizedProgram.{u} n).compile.multiplications =
      2 * (monicReductionCircuit.{u} n).multiplications :=
  Circuit.linearizedProgram_multiplications (monicReductionCircuit.{u} n)
theorem monicReductionPreparedForward_multiplications (n : ℕ) :
    (monicReductionPreparedForward.{u} n).multiplications =
      3 * (monicReductionCircuit.{u} n).multiplications :=
  Circuit.preparedForward_multiplications (monicReductionCircuit.{u} n)
theorem monicReductionPreparedTranspose_multiplications (n : ℕ) :
    (monicReductionPreparedTranspose.{u} n).multiplications =
      3 * (monicReductionCircuit.{u} n).multiplications :=
  Circuit.preparedTranspose_multiplications (monicReductionCircuit.{u} n)
end DivisionFree.PolynomialArithmetic
end
section
namespace AlmostLinearModComp.Composition.M
open AlmostLinearModComp.Composition PF FC DivisionFree DivisionFree.PolynomialArithmetic
  DivisionFree.Fourier
def mCyclicInput (n m : ℕ) : List Instr :=
  pcomp (pbundle ((List.range (2 * m)).map fun k =>
      if k % m < n then [.wire [k / m * n + k % m]] else [.const 0 1]))
    [.wire (List.range (2 * m))]
theorem mCyclicInput_rep (n m : ℕ) [NeZero m] :
    PRep (mCyclicInput n m) (cyclicInput n m) (en (Bool × Fin n)) (en (Bool × ZMod m)) := by
  unfold mCyclicInput cyclicInput
  refine rep_comp (rep_bundle' (en (Bool × ZMod m)) _ _ (by rfl) (eO := eUnit) ?_) ?_
  · rintro ⟨x, z⟩
    have hi : z.val < m := ZMod.val_lt z
    have hval : ((en (Bool × ZMod m)) (x, z)).val = (if x then 1 else 0) * m + z.val := by
      cases x <;> (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega))
    have hm : ((en (Bool × ZMod m)) (x, z)).val % m = z.val := by
      rw [hval, Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hi
    have hd : ((en (Bool × ZMod m)) (x, z)).val / m = if x then 1 else 0 := by
      rw [hval, Nat.mul_comm, Nat.mul_add_div (Nat.pos_of_ne_zero (NeZero.ne m)),
        Nat.div_eq_of_lt hi]
      simp
    by_cases h : z.val < n
    · rw [if_pos (by rw [hm]; exact h), dif_pos h, hm, hd]
      exact rep_wire' _ _ _ _ (by rfl) (fun _ => by cases x <;> (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)))
    · rw [if_neg (by rw [hm]; exact h), dif_neg h]; exact PRep.zero _ _
  · exact rep_wire_range _ _ _ _ (by rfl) (fun o => by (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)))
def mCyclicFullProduct (n m : ℕ) (P N : List Instr) : List Instr :=
  pcomp (mCyclicInput n m) (pcomp P (pcomp N [.wire ((List.range (2 * n)).map (· % m))]))
theorem mCyclicFullProduct_rep (n m : ℕ) [NeZero m] {P N : List Instr}
    {P' : DivisionFree.Circuit (Bool × ZMod m) (ZMod m)} {N' : DivisionFree.Circuit (ZMod m) (ZMod m)}
    (hP : PRep P P' (en (Bool × ZMod m)) (en (ZMod m)))
    (hN : PRep N N' (en (ZMod m)) (en (ZMod m))) :
    PRep (mCyclicFullProduct n m P N) (cyclicFullProduct n m P' N')
      (en (Bool × Fin n)) (en (Fin (2 * n))) := by
  unfold mCyclicFullProduct cyclicFullProduct
  refine rep_comp (mCyclicInput_rep n m) (rep_comp hP (rep_comp hN ?_))
  exact rep_wire_map' _ _ _ _ _ (by rfl) (fun o => by (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)))
def mBezoutPostprocess (n : ℕ) (u v : ℤ) : List Instr :=
  pcomp (pbundle ((List.range (2 * n)).map fun k =>
      mSum (pcomp (ppair [.const u 1] [.wire [k]]) (pcomp [.wire [0, 1]] [.mul]))
        (pcomp (ppair [.const v 1] [.wire [2 * n + k]]) (pcomp [.wire [0, 1]] [.mul]))))
    [.wire (List.range (2 * n))]
theorem mBezoutPostprocess_rep (n : ℕ) (u v : ℤ) :
    PRep (mBezoutPostprocess n u v) (bezoutPostprocess n u v)
      (en (Fin (2 * n) ⊕ Fin (2 * n))) (en (Fin (2 * n))) := by
  unfold mBezoutPostprocess bezoutPostprocess
  refine rep_comp (rep_bundle' (en (Fin (2 * n))) _ _ (by rfl) (eO := eUnit) ?_) ?_
  · intro k
    simp only [en_fin]
    refine mSum_rep ?_ ?_
    · refine rep_comp (eJ := eSum eUnit eUnit) (rep_pair (PRep.integer _ _ _) ?_)
        (rep_comp ?_ PRep.mul)
      · exact rep_wire' _ _ _ _ (by rfl) (fun _ => by (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)))
      · exact rep_wire' _ _ _ _ (by rfl) (fun o => by cases o <;> rfl)
    · refine rep_comp (eJ := eSum eUnit eUnit) (rep_pair (PRep.integer _ _ _) ?_)
        (rep_comp ?_ PRep.mul)
      · exact rep_wire' _ _ _ _ (by rfl) (fun _ => by (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)))
      · exact rep_wire' _ _ _ _ (by rfl) (fun o => by cases o <;> rfl)
  · exact rep_wire_range _ _ _ _ (by rfl) (fun o => by (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)))
def mCombineScaledFullMultipliers (n : ℕ) (u v : ℤ) (A B : List Instr) : List Instr :=
  pcomp (ppair A B) (mBezoutPostprocess n u v)
theorem mCombineScaledFullMultipliers_rep {n : ℕ} {d e u v : ℤ}
    (A : ScaledFullMultiplier.{0} n d) (B : ScaledFullMultiplier.{0} n e)
    (hbez : u * d + v * e = 1) {PA PB : List Instr}
    (hA : PRep PA A.circuit (en (Bool × Fin n)) (en (Fin (2 * n))))
    (hB : PRep PB B.circuit (en (Bool × Fin n)) (en (Fin (2 * n)))) :
    PRep (mCombineScaledFullMultipliers n u v PA PB)
      (combineScaledFullMultipliers A B hbez).circuit
      (en (Bool × Fin n)) (en (Fin (2 * n))) :=
  rep_comp (rep_pair hA hB) (mBezoutPostprocess_rep n u v)
def mPrimePowerFullMultiplier (p n : ℕ) : List Instr :=
  mCyclicFullProduct n (p ^ paddedExponent p n) (mPrimePowerCircuit p (paddedExponent p n))
    (mPrimeNormalize p (Nat.log p (2 * n) + 1))
theorem mPrimePowerFullMultiplier_rep (p n : ℕ) [NeZero p] (hp : p.Prime) (hn : 1 ≤ n) :
    PRep (mPrimePowerFullMultiplier p n) (primePowerFullMultiplier.{0} p n hp hn).circuit
      (en (Bool × Fin n)) (en (Fin (2 * n))) :=
  mCyclicFullProduct_rep n _ (mPrimePowerCircuit_rep p _) (mPrimeNormalize_rep p _ hp)
def mTernaryFullMultiplier (n : ℕ) : List Instr :=
  mCyclicFullProduct n (3 ^ paddedExponent 3 n) (mTernaryCircuit (paddedExponent 3 n))
    (mPrimeNormalize 3 (Nat.log 3 (2 * n) + 1))
theorem mTernaryFullMultiplier_rep (n : ℕ) (hn : 1 ≤ n) :
    PRep (mTernaryFullMultiplier n) (ternaryFullMultiplier.{0} n hn).circuit
      (en (Bool × Fin n)) (en (Fin (2 * n))) :=
  mCyclicFullProduct_rep n _ (mTernaryCircuit_rep _) (mPrimeNormalize_rep 3 _ (by norm_num))
def mFastFullMultiplier (n : ℕ) : List Instr :=
  if 1 ≤ n then
    mCombineScaledFullMultipliers n
      (twoThreeBoundedU (primePowerScale (paddedExponent 2 n)) (primePowerScale (paddedExponent 3 n)))
      (twoThreeBoundedV (primePowerScale (paddedExponent 2 n)) (primePowerScale (paddedExponent 3 n)))
      (mPrimePowerFullMultiplier 2 n) (mTernaryFullMultiplier n)
  else mFullSchoolbookCircuit n
theorem mFastFullMultiplier_rep (n : ℕ) :
    PRep (mFastFullMultiplier n) (fastFullMultiplier.{0} n).circuit
      (en (Bool × Fin n)) (en (Fin (2 * n))) := by
  unfold mFastFullMultiplier fastFullMultiplier
  split_ifs with hn
  · exact mCombineScaledFullMultipliers_rep _ _ _
      (mPrimePowerFullMultiplier_rep 2 n Nat.prime_two hn) (mTernaryFullMultiplier_rep n hn)
  · exact mFullSchoolbookCircuit_rep n
def mFastMultiplier (n : ℕ) : List Instr := pcomp (mFastFullMultiplier n) [.wire (List.range n)]
theorem mFastMultiplier_rep (n : ℕ) :
    PRep (mFastMultiplier n) (fastMultiplier.{0} n).circuit (en (Bool × Fin n)) (en (Fin n)) :=
  rep_comp (mFastFullMultiplier_rep n) (rep_wire_range _ _ _ _ (by rfl) (fun o => by (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega))))
def mNewtonStepCircuit (n : ℕ) (A : List Instr) : List Instr :=
  pcomp (ppair [.wire ((List.range n).map (n + ·))] A)
    (pcomp (ppair [.wire (List.range n)] (pcomp [.wire ((List.range n).map (n + ·))] (mTwoMinus n)))
      (pcomp [.wire (List.range (2 * n))] A))
theorem mNewtonStepCircuit_rep {n : ℕ} (A : Multiplier.{0} n) {PA : List Instr}
    (hA : PRep PA A.circuit (en (Bool × Fin n)) (en (Fin n))) :
    PRep (mNewtonStepCircuit n PA) (newtonStepCircuit A) (en (Bool × Fin n)) (en (Fin n)) := by
  unfold mNewtonStepCircuit newtonStepCircuit
  refine rep_comp (eJ := eSum (en (Fin n)) (en (Fin n)))
    (rep_pair (rep_wire_map' _ _ _ _ _ (by rfl) (fun o => by (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)))) hA) ?_
  refine rep_comp (eJ := eSum (en (Fin n)) (en (Fin n))) (rep_pair (rep_wire_range _ _ _ _ (by rfl) (fun o => by (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega))))
    (rep_comp (rep_wire_map' _ _ _ _ _ (by rfl) (fun o => by (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)))) (mTwoMinus_rep n))) ?_
  refine rep_comp (rep_wire_range _ _ _ _ (by rfl) (fun o => ?_)) hA
  obtain ⟨x, i⟩ := o
  cases x <;> (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega))
def mInversePowerCircuit : ℕ → List Instr
  | 0 => [.const 1 1]
  | k + 1 =>
    pcomp (ppair [.wire (List.range (2 ^ (k + 1)))]
        (pcomp (mResize (2 ^ (k + 1)) (2 ^ k))
          (pcomp (mInversePowerCircuit k) (mResize (2 ^ k) (2 ^ (k + 1))))))
      (pcomp [.wire (List.range (2 * 2 ^ (k + 1)))]
        (mNewtonStepCircuit (2 ^ (k + 1)) (mFastMultiplier (2 ^ (k + 1)))))
theorem mInversePowerCircuit_rep : ∀ k : ℕ,
    PRep (mInversePowerCircuit k) (inversePowerCircuit.{0} k) (en (Fin (2 ^ k))) (en (Fin (2 ^ k)))
  | 0 => PRep.integer 1 _ _
  | k + 1 => by
    unfold mInversePowerCircuit inversePowerCircuit
    refine rep_comp (eJ := eSum (en (Fin (2 ^ (k + 1)))) (en (Fin (2 ^ (k + 1))))) (rep_pair (rep_wire_range _ _ _ _ (by rfl) (fun o => by (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega))))
      (rep_comp (mResize_rep _ _) (rep_comp (mInversePowerCircuit_rep k) (mResize_rep _ _)))) ?_
    refine rep_comp (rep_wire_range _ _ _ _ (by rfl) (fun o => ?_))
      (mNewtonStepCircuit_rep _ (mFastMultiplier_rep _))
    obtain ⟨x, i⟩ := o
    cases x <;> (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega))
def mSeriesInverseCircuit (n : ℕ) : List Instr :=
  if n = 0 then [.const 0 0] else
    pcomp (mResize n (2 ^ Nat.clog 2 n))
      (pcomp (mInversePowerCircuit (Nat.clog 2 n)) (mResize (2 ^ Nat.clog 2 n) n))
theorem mSeriesInverseCircuit_rep (n : ℕ) :
    PRep (mSeriesInverseCircuit n) (seriesInverseCircuit.{0} n) (en (Fin n)) (en (Fin n)) := by
  unfold mSeriesInverseCircuit seriesInverseCircuit
  split_ifs with h
  · subst h; exact PRep.zero _ _
  · exact rep_comp (mResize_rep _ _) (rep_comp (mInversePowerCircuit_rep _) (mResize_rep _ _))
def mMonicPrepare (n : ℕ) : List Instr :=
  ppair [.wire (List.range n)] (pcomp (mReverseMonicPrefix n) (mSeriesInverseCircuit n))
theorem mMonicPrepare_rep (n : ℕ) :
    PRep (mMonicPrepare n) (monicPrepare.{0} n) (en (Fin n)) (en (Fin n ⊕ Fin n)) :=
  rep_pair (rep_wire_range _ _ _ _ (by rfl) (fun o => by (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega))))
    (rep_comp (mReverseMonicPrefix_rep n) (mSeriesInverseCircuit_rep n))
def mQuotientFromInverse (n : ℕ) : List Instr :=
  pcomp (ppair (pcomp [.wire ((List.range (2 * n)).map (n + ·))] (mHighReverse n))
      [.wire (List.range n)])
    (pcomp [.wire (List.range (2 * n))] (pcomp (mFastMultiplier n) (mReverseVector n)))
theorem mQuotientFromInverse_rep (n : ℕ) :
    PRep (mQuotientFromInverse n) (quotientFromInverse.{0} n)
      (en (Fin n ⊕ Fin (2 * n))) (en (Fin n)) := by
  unfold mQuotientFromInverse quotientFromInverse
  refine rep_comp (eJ := eSum (en (Fin n)) (en (Fin n))) (rep_pair (rep_comp (rep_wire_map' _ _ _ _ _ (by rfl) (fun o => by (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega))))
    (mHighReverse_rep n)) (rep_wire_range _ _ _ _ (by rfl) (fun o => by (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega))))) ?_
  refine rep_comp (rep_wire_range _ _ _ _ (by rfl) (fun o => ?_))
    (rep_comp (mFastMultiplier_rep n) (mReverseVector_rep n))
  obtain ⟨x, i⟩ := o
  cases x <;> (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega))
def mPreparedRemainder (n : ℕ) : List Instr :=
  pcomp (ppair [.wire (List.range (n + n + 2 * n))]
      (pcomp [.wire ((List.range (n + 2 * n)).map (n + ·))] (mQuotientFromInverse n)))
    (pcomp (ppair [.wire ((List.range n).map (n + n + ·))]
        (pcomp [.wire ((List.range (2 * n)).map fun k =>
            if k < n then k else n + n + 2 * n + (k - n))] (mFastMultiplier n)))
      (pcomp [.wire (List.range (2 * n))] (mVectorSub n)))
theorem mPreparedRemainder_rep (n : ℕ) :
    PRep (mPreparedRemainder n) (preparedRemainder.{0} n)
      (en ((Fin n ⊕ Fin n) ⊕ Fin (2 * n))) (en (Fin n)) := by
  unfold mPreparedRemainder preparedRemainder
  refine rep_comp (eJ := eSum (en ((Fin n ⊕ Fin n) ⊕ Fin (2 * n))) (en (Fin n))) (rep_pair (rep_wire_range _ _ _ _ (by rfl) (fun o => by (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega))))
    (rep_comp (rep_wire_map' _ _ _ _ _ (by rfl) (fun o => ?_)) (mQuotientFromInverse_rep n))) ?_
  · rcases o with o | o <;> (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega))
  refine rep_comp (eJ := eSum (en (Fin n)) (en (Fin n)))
    (rep_pair (rep_wire_map' _ _ _ _ _ (by rfl) (fun o => by (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega))))
    (rep_comp (rep_wire_map' _ _ _ _ _ (by rfl) (fun o => ?_)) (mFastMultiplier_rep n))) ?_
  · obtain ⟨x, i⟩ := o
    cases x <;> (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega))
  refine rep_comp (rep_wire_range _ _ _ _ (by rfl) (fun o => ?_)) (mVectorSub_rep n)
  obtain ⟨x, i⟩ := o
  cases x <;> (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega))
def mPreparedQuotientProduct (n : ℕ) : List Instr :=
  pcomp (ppair [.wire (List.range (n + n))]
      (pcomp [.wire ((List.range (2 * n)).map (n + n + ·))] (mFastFullMultiplier n)))
    (mPreparedRemainder n)
theorem mPreparedQuotientProduct_rep (n : ℕ) :
    PRep (mPreparedQuotientProduct n) (preparedQuotientProduct.{0} n)
      (en ((Fin n ⊕ Fin n) ⊕ (Bool × Fin n))) (en (Fin n)) := by
  unfold mPreparedQuotientProduct preparedQuotientProduct
  refine rep_comp (eJ := eSum (en (Fin n ⊕ Fin n)) (en (Fin (2 * n)))) (rep_pair (rep_wire_range _ _ _ _ (by rfl) (fun o => by (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega))))
    (rep_comp (rep_wire_map' _ _ _ _ _ (by rfl) (fun o => by (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)))) (mFastFullMultiplier_rep n)))
    (mPreparedRemainder_rep n)
def mMonicReductionCircuit (n : ℕ) : List Instr :=
  pcomp (ppair (pcomp [.wire (List.range n)] (mMonicPrepare n))
      [.wire ((List.range (2 * n)).map (n + ·))])
    (mPreparedRemainder n)
theorem mMonicReductionCircuit_rep (n : ℕ) :
    PRep (mMonicReductionCircuit n) (monicReductionCircuit.{0} n)
      (en (Fin n ⊕ Fin (2 * n))) (en (Fin n)) := by
  unfold mMonicReductionCircuit monicReductionCircuit
  exact rep_comp (eJ := eSum (en (Fin n ⊕ Fin n)) (en (Fin (2 * n)))) (rep_pair (rep_comp (rep_wire_range _ _ _ _ (by rfl) (fun o => by (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)))) (mMonicPrepare_rep n))
    (rep_wire_map' _ _ _ _ _ (by rfl) (fun o => by (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega))))) (mPreparedRemainder_rep n)
end AlmostLinearModComp.Composition.M
end


