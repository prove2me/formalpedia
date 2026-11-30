-- Prove2me | Definitions.hex_2c.hex_d9.Def_ALMC_026
-- name    : ALMC_026
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:56:08.40806+00:00
-- url     : https://prove2.me/theorems/2cd96c03-053a-5ff4-9d1f-90affc40c7f2
-- title:
--   Almost-linear modular composition library, part 026
-- statement:
--   Part `ALMC_026` of the formal library behind the uniform almost-linear modular-composition circuits (Zhou--Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings, Theorem 1.1): the authors' division-free arithmetic and almost-linear modular-composition Lean developments (ported to this Mathlib), flat platform circuits, postfix circuit programs and their polynomial-time generation, and computable mirrors of the circuit builders. It contains the modules `Solutions.AL.TargetPowers`, `Solutions.AL.DigitTargets` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ALMC_007`, `Definitions.Def_ALMC_024`.
-- source:
--   Y. Zhou and M. Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings (Theorem 1.1); authors' Lean repositories almost-linear-modular-composition-lean and division-free-arithmetic-lean (Apache-2.0); modules listed in the description

import Mathlib.RingTheory.AdjoinRoot
import Definitions.hex_ab.hex_d0.Def_ALMC_007
import Definitions.hex_b9.hex_1d.Def_ALMC_024

section
namespace AlmostLinear
open DivisionFree
open DivisionFree.PolynomialArithmetic
universe u
def powerRowInput (n k : ℕ) :
    ((Fin n ⊕ Fin n) ⊕ (Bool × Fin n)) →
      (((Fin n ⊕ Fin n) ⊕ Fin n) ⊕ (Fin (k + 1) × Fin n)) := fun z =>
  match z with
  | .inl data => .inl (.inl data)
  | .inr (_, j) => .inr (⟨k, by omega⟩, j)
def joinPowerRows (n k : ℕ) :
    (Fin (k + 2) × Fin n) → (Fin (k + 1) × Fin n ⊕ Fin n) := fun row =>
  if hi : row.1.val < k + 1 then
    .inl (⟨row.1.val, hi⟩, row.2)
  else .inr row.2
noncomputable def preparedTargetPowers (n : ℕ) : (k : ℕ) →
    Circuit ((Fin n ⊕ Fin n) ⊕ Fin n) (Fin (k + 1) × Fin n)
  | 0 => .wire fun row => Sum.inr row.2
  | k + 1 =>
      .comp
        (.pair (.wire id) (preparedTargetPowers n k))
        (.comp
          (.pair (.wire fun row : Fin (k + 1) × Fin n => Sum.inr row)
            (.comp (.wire (powerRowInput n k)) (preparedQuotientProduct.{u} n)))
          (.wire (joinPowerRows n k)))
theorem preparedTargetPowers_base_eval {R : Type u} [CommRing R]
    (n : ℕ) (a v b : Fin n → R) (j : Fin n) :
    (preparedTargetPowers.{u} n 0).eval (Sum.elim (Sum.elim a v) b) (0, j) = b j := by
  simp [preparedTargetPowers]
theorem preparedTargetPowers_succ_old_eval {R : Type u} [CommRing R]
    (n k : ℕ) (a v b : Fin n → R) (i : Fin (k + 1)) (j : Fin n) :
    (preparedTargetPowers.{u} n (k + 1)).eval (Sum.elim (Sum.elim a v) b)
        (Fin.castLE (by omega) i, j) =
      (preparedTargetPowers.{u} n k).eval (Sum.elim (Sum.elim a v) b) (i, j) := by
  have hcond : (Fin.castLE (by omega : k + 1 ≤ k + 2) i).val ≤ k := by
    simp
    omega
  have hcond' : i.val ≤ k := by omega
  have hsel : joinPowerRows n k
      (Fin.castLE (by omega : k + 1 ≤ k + 2) i, j) = Sum.inl (i, j) := by
    simp [joinPowerRows, hcond']
  simp only [preparedTargetPowers, Circuit.eval_comp_function,
    Circuit.eval_pair_function, Circuit.eval_wire_function, hsel,
    Sum.elim_inl, Sum.elim_inr]
theorem preparedTargetPowers_succ_last_eval {R : Type u} [CommRing R]
    (n k : ℕ) (a v b : Fin n → R) (j : Fin n) :
    (preparedTargetPowers.{u} n (k + 1)).eval (Sum.elim (Sum.elim a v) b)
        (⟨k + 1, by omega⟩, j) =
      (preparedQuotientProduct.{u} n).eval
        (Sum.elim (Sum.elim a v) (fun z : Bool × Fin n =>
          (preparedTargetPowers.{u} n k).eval (Sum.elim (Sum.elim a v) b)
            (⟨k, by omega⟩, z.2))) j := by
  have hsel : joinPowerRows n k (⟨k + 1, by omega⟩, j) = Sum.inr j := by
    simp [joinPowerRows]
  have hinput : (fun o : (Fin n ⊕ Fin n) ⊕ (Bool × Fin n) =>
      Sum.elim (fun o => Sum.elim (Sum.elim a v) b o)
        ((preparedTargetPowers.{u} n k).eval (Sum.elim (Sum.elim a v) b))
        (powerRowInput n k o)) =
      Sum.elim (Sum.elim a v) (fun z : Bool × Fin n =>
        (preparedTargetPowers.{u} n k).eval (Sum.elim (Sum.elim a v) b)
          (⟨k, by omega⟩, z.2)) := by
    funext z
    cases z with
    | inl data => rfl
    | inr pair => cases pair; rfl
  simp only [preparedTargetPowers, Circuit.eval_comp_function,
    Circuit.eval_pair_function, Circuit.eval_wire_function, id_eq, hsel, Sum.elim_inr]
  rw [hinput]
theorem preparedTargetPowers_cost (n k : ℕ) :
    (preparedTargetPowers.{u} n k).cost =
      k * (3 * (fastFullMultiplier.{u} n).cost + 2 * n) := by
  induction k with
  | zero => simp [preparedTargetPowers, Circuit.wire_cost]
  | succ k ih =>
      simp [preparedTargetPowers, Circuit.comp_cost, Circuit.pair_cost,
        Circuit.wire_cost, preparedQuotientProduct_cost, ih]
      ring
theorem preparedTargetPowers_constantBits (n k : ℕ) :
    (preparedTargetPowers.{u} n k).constantBits =
      k * (3 * (fastFullMultiplier.{u} n).circuit.constantBits) := by
  induction k with
  | zero => simp [preparedTargetPowers, Circuit.constantBits]
  | succ k ih =>
      simp [preparedTargetPowers, Circuit.constantBits,
        preparedQuotientProduct_constantBits, ih]
      ring
theorem preparedTargetPowers_correct {R : Type u} [CommRing R]
    (n k : ℕ) (a v b : Fin n → R)
    (hv : (Polynomial.X : Polynomial R) ^ n ∣
      1 - Polynomial.reflect n (monicPolynomial n a) * vectorPolynomial n v) :
    ∀ i : Fin (k + 1),
      AdjoinRoot.mk (monicPolynomial n a)
          (vectorPolynomial n (fun j =>
            (preparedTargetPowers.{u} n k).eval (Sum.elim (Sum.elim a v) b) (i, j))) =
        AdjoinRoot.mk (monicPolynomial n a) (vectorPolynomial n b) ^ (2 ^ i.val) := by
  induction k with
  | zero =>
      intro i
      have hi : i = 0 := Fin.eq_zero i
      subst i
      simp only [preparedTargetPowers_base_eval]
      simp
  | succ k ih =>
      intro i
      by_cases hi : i.val < k + 1
      · let i' : Fin (k + 1) := ⟨i.val, hi⟩
        have hrow : (Fin.castLE (by omega : k + 1 ≤ k + 2) i') = i := by
          apply Fin.ext
          rfl
        rw [← hrow]
        have hvec : vectorPolynomial n (fun j =>
            (preparedTargetPowers.{u} n (k + 1)).eval
              (Sum.elim (Sum.elim a v) b) (Fin.castLE (by omega) i', j)) =
            vectorPolynomial n (fun j =>
              (preparedTargetPowers.{u} n k).eval
                (Sum.elim (Sum.elim a v) b) (i', j)) := by
          congr 1
          funext j
          exact preparedTargetPowers_succ_old_eval n k a v b i' j
        rw [hvec]
        simpa [i'] using ih i'
      · have hi' : i.val = k + 1 := by omega
        let last : Fin (k + 1) := ⟨k, by omega⟩
        have hlast : (⟨k + 1, by omega⟩ : Fin (k + 2)) = i := by
          apply Fin.ext
          simpa using hi'.symm
        rw [← hlast]
        let q : AdjoinRoot (monicPolynomial n a) :=
          AdjoinRoot.mk (monicPolynomial n a)
            (vectorPolynomial n (fun j =>
              (preparedTargetPowers.{u} n k).eval (Sum.elim (Sum.elim a v) b) (last, j)))
        have hvec : vectorPolynomial n (fun j =>
            (preparedTargetPowers.{u} n (k + 1)).eval
              (Sum.elim (Sum.elim a v) b) (⟨k + 1, by omega⟩, j)) =
            vectorPolynomial n ((preparedQuotientProduct.{u} n).eval
              (Sum.elim (Sum.elim a v) (fun z : Bool × Fin n =>
                (preparedTargetPowers.{u} n k).eval
                  (Sum.elim (Sum.elim a v) b) (last, z.2)))) := by
          congr 1
          funext j
          simpa [last] using preparedTargetPowers_succ_last_eval n k a v b j
        rw [hvec]
        have ihlast : q = AdjoinRoot.mk (monicPolynomial n a) (vectorPolynomial n b) ^
            (2 ^ k) := by
          dsimp [q]
          simpa [last] using ih last
        have hrowclass : AdjoinRoot.mk (monicPolynomial n a)
            (vectorPolynomial n ((preparedQuotientProduct.{u} n).eval
              (Sum.elim (Sum.elim a v) (fun z : Bool × Fin n =>
                (preparedTargetPowers.{u} n k).eval
                  (Sum.elim (Sum.elim a v) b) (last, z.2))))) = q * q := by
          dsimp [q]
          rw [preparedQuotientProduct_correct n a v
            (fun z : Bool × Fin n =>
              (preparedTargetPowers.{u} n k).eval
                (Sum.elim (Sum.elim a v) b) (last, z.2)) hv,
            DivisionFree.PolynomialArithmetic.mk_modByMonic, map_mul]
        rw [hrowclass, ihlast]
        have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
          rw [Nat.pow_succ]
          ring
        rw [hpow, pow_add]
noncomputable def targetPowersCircuit (n k : ℕ) :
    Circuit (Fin n ⊕ Fin n) (Fin (k + 1) × Fin n) :=
  .comp
    (.pair
      (.comp (.wire Sum.inl) (monicPrepare.{u} n))
      (.wire Sum.inr))
    (preparedTargetPowers.{u} n k)
theorem targetPowersCircuit_correct {R : Type u} [CommRing R]
    (n k : ℕ) (a b : Fin n → R) :
    ∀ i : Fin (k + 1),
      AdjoinRoot.mk (monicPolynomial n a)
          (vectorPolynomial n (fun j =>
            (targetPowersCircuit.{u} n k).eval (Sum.elim a b) (i, j))) =
        AdjoinRoot.mk (monicPolynomial n a) (vectorPolynomial n b) ^ (2 ^ i.val) := by
  let v : Fin n → R := fun i =>
    (fastSeriesInverse.{u} n).circuit.eval ((reverseMonicPrefix n).eval a) i
  have hv : (Polynomial.X : Polynomial R) ^ n ∣
      1 - Polynomial.reflect n (monicPolynomial n a) * vectorPolynomial n v := by
    have h := monicPrepare_inverse n a
    rw [monicPrepare_eval] at h
    simpa [v] using h
  have hprep : (monicPrepare.{u} n).eval a = Sum.elim a v := by
    simpa [v] using monicPrepare_eval n a
  intro i
  simp only [targetPowersCircuit, Circuit.eval_comp_function,
    Circuit.eval_pair_function, Circuit.eval_wire_function]
  have hmod : (fun o : Fin n => Sum.elim a b (Sum.inl o)) = a := by
    funext j
    rfl
  have hbase : (fun o : Fin n => Sum.elim a b (Sum.inr o)) = b := by
    funext j
    rfl
  rw [hmod, hbase]
  have heval : Sum.elim ((monicPrepare.{u} n).eval a) b =
      Sum.elim (Sum.elim a v) b := by rw [hprep]
  simpa only [heval] using preparedTargetPowers_correct n k a v b hv i
theorem targetPowersCircuit_cost (n k : ℕ) :
    (targetPowersCircuit.{u} n k).cost =
      (fastSeriesInverse.{u} n).cost +
        k * (3 * (fastFullMultiplier.{u} n).cost + 2 * n) := by
  simp [targetPowersCircuit, monicPrepare_cost, preparedTargetPowers_cost,
    Circuit.comp_cost, Circuit.pair_cost, Circuit.wire_cost]
theorem targetPowersCircuit_constantBits (n k : ℕ) :
    (targetPowersCircuit.{u} n k).constantBits =
      (monicPrepare.{u} n).constantBits +
        k * (3 * (fastFullMultiplier.{u} n).circuit.constantBits) := by
  simp [targetPowersCircuit, preparedTargetPowers_constantBits, Circuit.constantBits]
theorem targetPowersCircuit_constantBits_le (n k : ℕ) :
    (targetPowersCircuit.{u} n k).constantBits ≤
      2 + 240 * n * (Nat.log 2 (n + 1) + 3) +
        90 * k * n * (Nat.log 2 (2 * n) + 1) := by
  have hi := monicPrepare_constantBits_le.{u} n
  have hm := fastFullMultiplier_constantBits_le.{u} n
  have hm3 : 3 * (fastFullMultiplier.{u} n).circuit.constantBits ≤
      90 * n * (Nat.log 2 (2 * n) + 1) := by
    have h := Nat.mul_le_mul_left 3 hm
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
  have hk := Nat.mul_le_mul_left k hm3
  rw [targetPowersCircuit_constantBits]
  calc
    _ ≤ 2 + 240 * n * (Nat.log 2 (n + 1) + 3) +
        k * (90 * n * (Nat.log 2 (2 * n) + 1)) := Nat.add_le_add hi hk
    _ = 2 + 240 * n * (Nat.log 2 (n + 1) + 3) +
        90 * k * n * (Nat.log 2 (2 * n) + 1) := by ring
theorem targetPowersCircuit_cantor_cost_le (n k : ℕ) :
    (targetPowersCircuit.{u} n k).cost ≤
      (7148 + 2680 * k) * n *
        (Nat.log 2 (2 * n + 2) + 3) *
        (Nat.log 2 (Nat.log 2 (2 * n + 2) + 3) + 2) := by
  let B := Nat.log 2 (2 * n + 2) + 3
  let C := B * (Nat.log 2 B + 2)
  have hA : Nat.log 2 (n + 1) + 3 ≤ B := by
    have h := Nat.log_mono_right (b := 2) (show n + 1 ≤ 2 * n + 2 by omega)
    dsimp [B]
    omega
  have hL : Nat.log 2 (2 * n) + 1 ≤ B := by
    have h := Nat.log_mono_right (b := 2) (show 2 * n ≤ 2 * n + 2 by omega)
    dsimp [B]
    omega
  have hlogA : Nat.log 2 (Nat.log 2 (n + 1) + 3) + 2 ≤ Nat.log 2 B + 2 := by
    have h := Nat.log_mono_right (b := 2) hA
    omega
  have hlogL : Nat.log 2 (Nat.log 2 (2 * n) + 1) + 2 ≤ Nat.log 2 B + 2 := by
    have h := Nat.log_mono_right (b := 2) hL
    omega
  have hfacA : (Nat.log 2 (n + 1) + 3) *
      (Nat.log 2 (Nat.log 2 (n + 1) + 3) + 2) ≤ C := by
    exact Nat.mul_le_mul hA (by simpa [B] using hlogA)
  have hfacL : (Nat.log 2 (2 * n) + 1) *
      (Nat.log 2 (Nat.log 2 (2 * n) + 1) + 2) ≤ C := by
    exact Nat.mul_le_mul hL (by simpa [B] using hlogL)
  have hfacpos : 2 ≤ C := by
    dsimp [C, B]
    have hB : 1 ≤ Nat.log 2 (2 * n + 2) + 3 := by omega
    have hlog : 2 ≤ Nat.log 2 (Nat.log 2 (2 * n + 2) + 3) + 2 := by omega
    nlinarith
  have hi := fastSeriesInverse_cantor_cost_le.{u} n
  have hm := fastFullMultiplier_cantor_log_cost_le.{u} n
  have hi' : (fastSeriesInverse.{u} n).cost ≤ 7148 * n * C := by
    calc
      _ ≤ 7148 * n * ((Nat.log 2 (n + 1) + 3) *
          (Nat.log 2 (Nat.log 2 (n + 1) + 3) + 2)) := by
        simpa [Nat.mul_assoc] using hi
      _ ≤ 7148 * n * C := by
        exact Nat.mul_le_mul_left (7148 * n) hfacA
  have hm' : (fastFullMultiplier.{u} n).cost ≤ 893 * n * C := by
    calc
      _ ≤ 893 * n * ((Nat.log 2 (2 * n) + 1) *
          (Nat.log 2 (Nat.log 2 (2 * n) + 1) + 2)) := by
        simpa [Nat.mul_assoc] using hm
      _ ≤ 893 * n * C := by
        exact Nat.mul_le_mul_left (893 * n) hfacL
  have hstep : 3 * (fastFullMultiplier.{u} n).cost + 2 * n ≤ 2680 * n * C := by
    have hmul := Nat.mul_le_mul_left 3 hm'
    have hn := Nat.mul_le_mul_left n hfacpos
    nlinarith
  have htotal : (fastSeriesInverse.{u} n).cost +
      k * (3 * (fastFullMultiplier.{u} n).cost + 2 * n) ≤
        7148 * n * C + k * (2680 * n * C) := by
    exact Nat.add_le_add hi' (Nat.mul_le_mul_left k hstep)
  have hcalc : (targetPowersCircuit.{u} n k).cost ≤ (7148 + 2680 * k) * n * C := by
    rw [targetPowersCircuit_cost]
    calc
      _ ≤ 7148 * n * C + k * (2680 * n * C) := htotal
      _ = (7148 + 2680 * k) * n * C := by ring
  simpa [B, C, Nat.mul_assoc] using hcalc
end AlmostLinear
end
section
namespace AlmostLinear
open DivisionFree
open DivisionFree.PolynomialArithmetic
universe u
noncomputable def digitTargetsCircuit (n : ℕ) (es : List ℕ) :
    Circuit (Fin n ⊕ Fin n) (Fin (dyadicRadices es).length × Fin n) :=
  .comp (targetPowersCircuit.{u} n es.sum)
    (.wire fun out =>
      (⟨dyadicWeightExponent es out.1, by
          exact Nat.lt_succ_of_le (dyadicWeightExponent_le_sum es out.1)⟩, out.2))
theorem digitTargetsCircuit_cost (n : ℕ) (es : List ℕ) :
    (digitTargetsCircuit.{u} n es).cost =
      (fastSeriesInverse.{u} n).cost +
        es.sum * (3 * (fastFullMultiplier.{u} n).cost + 2 * n) := by
  simp [digitTargetsCircuit, targetPowersCircuit_cost]
theorem digitTargetsCircuit_correct {R : Type u} [CommRing R]
    (n : ℕ) (es : List ℕ) (a b : Fin n → R) :
    ∀ i : Fin (dyadicRadices es).length,
      AdjoinRoot.mk (monicPolynomial n a)
          (vectorPolynomial n (fun j =>
            (digitTargetsCircuit.{u} n es).eval (Sum.elim a b) (i, j))) =
        AdjoinRoot.mk (monicPolynomial n a) (vectorPolynomial n b) ^
          (finiteWeight (dyadicRadices es) i) := by
  intro i
  let row : Fin (es.sum + 1) :=
    ⟨dyadicWeightExponent es i,
      Nat.lt_succ_of_le (dyadicWeightExponent_le_sum es i)⟩
  have hrow := targetPowersCircuit_correct.{u} (R := R) n es.sum a b row
  simpa [digitTargetsCircuit, row, finiteWeight_dyadicRadices] using hrow
theorem digitTargetsCircuit_constantBits (n : ℕ) (es : List ℕ) :
    (digitTargetsCircuit.{u} n es).constantBits =
      (targetPowersCircuit.{u} n es.sum).constantBits := by
  simp [digitTargetsCircuit, Circuit.comp_constantBits, Circuit.constantBits]
theorem digitTargetsCircuit_constantBits_le (n : ℕ) (es : List ℕ) :
    (digitTargetsCircuit.{u} n es).constantBits ≤
      2 + 240 * n * (Nat.log 2 (n + 1) + 3) +
        90 * es.sum * n * (Nat.log 2 (2 * n) + 1) := by
  rw [digitTargetsCircuit_constantBits]
  exact targetPowersCircuit_constantBits_le n es.sum
end AlmostLinear
end


