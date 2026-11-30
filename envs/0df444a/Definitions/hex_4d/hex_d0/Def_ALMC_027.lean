-- Prove2me | Definitions.hex_4d.hex_d0.Def_ALMC_027
-- name    : ALMC_027
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:05:42.18862+00:00
-- url     : https://prove2.me/theorems/4dd0cf55-0fab-5e0c-afec-2d650915a01d
-- title:
--   Almost-linear modular composition library, part 027
-- statement:
--   Part `ALMC_027` of the formal library behind the uniform almost-linear modular-composition circuits (Zhou--Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings, Theorem 1.1): the authors' division-free arithmetic and almost-linear modular-composition Lean developments (ported to this Mathlib), flat platform circuits, postfix circuit programs and their polynomial-time generation, and computable mirrors of the circuit builders. It contains the modules `Solutions.AL.QuotientFactorProduct`, `Solutions.AL.DyadicFactorProduct` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ALMC_026`.
-- source:
--   Y. Zhou and M. Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings (Theorem 1.1); authors' Lean repositories almost-linear-modular-composition-lean and division-free-arithmetic-lean (Apache-2.0); modules listed in the description

import Mathlib.RingTheory.AdjoinRoot
import Definitions.hex_2c.hex_d9.Def_ALMC_026

section
namespace AlmostLinear
open Polynomial DivisionFree DivisionFree.PolynomialArithmetic
universe u
noncomputable def quotientFactorOne (P : Type) (n : ℕ) :
    Circuit P (Fin n) :=
  .comp
    (.bundle fun i : Fin n =>
      if i.val = 0 then (.integer 1 : Circuit P PUnit) else .zero)
    (.wire fun i : Fin n => (i, PUnit.unit))
theorem quotientFactorOne_eval {R : Type u} [CommRing R]
    (P : Type) (n : ℕ) (x : P → R) (i : Fin n) :
    (quotientFactorOne P n).eval x i = if i.val = 0 then 1 else 0 := by
  by_cases hi : i.val = 0 <;>
    simp [quotientFactorOne, Circuit.eval_bundle_function, hi]
theorem quotientFactorOne_vectorPolynomial {R : Type u} [CommRing R]
    (n : ℕ) (hn : 0 < n) :
    vectorPolynomial n (fun i : Fin n => if i.val = 0 then 1 else 0) = (1 : R[X]) := by
  classical
  apply Polynomial.ext
  intro k
  by_cases hk : k < n
  · rw [vectorPolynomial_coeff_of_lt n k _ hk]
    by_cases hk0 : k = 0
    · subst k
      simp
    · simp [hk0, Polynomial.coeff_one]
  · rw [vectorPolynomial_coeff_eq_zero_of_ge n k _ (Nat.le_of_not_gt hk)]
    have hk0 : k ≠ 0 := by omega
    simp [hk0, Polynomial.coeff_one]
def quotientFactorProductSelect {P : Type} (n : ℕ)
    (selectData : (Fin n ⊕ Fin n) → P) (f : Fin n → P)
    : ((Fin n ⊕ Fin n) ⊕ (Bool × Fin n)) → (P ⊕ Fin n) :=
      fun z => match z with
        | .inl data => .inl (selectData data)
        | .inr (false, i) => .inl (f i)
        | .inr (true, i) => .inr i
noncomputable def quotientFactorProductStep {P : Type} (n : ℕ)
    (selectData : (Fin n ⊕ Fin n) → P) (f : Fin n → P)
    (R : Type u) [CommRing R] :
    Circuit (P ⊕ Fin n) (Fin n) :=
  .comp (.wire (quotientFactorProductSelect n selectData f))
    (preparedQuotientProduct.{u} n)
noncomputable def preparedFactorProduct (R : Type u) [CommRing R]
    {P : Type} [Fintype P] (n : ℕ) (selectData : (Fin n ⊕ Fin n) → P) :
    List (Fin n → P) → Circuit P (Fin n)
  | [] => quotientFactorOne P n
  | f :: fs =>
      .comp (.pair (.wire id) (preparedFactorProduct R n selectData fs))
        (quotientFactorProductStep n selectData f R)
theorem quotientFactorOne_cost (P : Type) (n : ℕ) :
    (quotientFactorOne P n).cost = 0 := by
  classical
  unfold quotientFactorOne
  rw [Circuit.comp_cost, Circuit.bundle_cost, Circuit.wire_cost]
  simp only [add_zero]
  apply Finset.sum_eq_zero
  intro i hi
  by_cases h : i.val = 0 <;> simp [h, Circuit.cost, Circuit.additions,
    Circuit.negations]
theorem quotientFactorOne_constantBits (P : Type) (n : ℕ) :
    (quotientFactorOne P n).constantBits = if n = 0 then 0 else 2 := by
  classical
  cases n with
  | zero => simp [quotientFactorOne, Circuit.constantBits]
  | succ n => simp [quotientFactorOne, Circuit.constantBits, Fin.sum_univ_succ]
theorem quotientFactorOne_constantBits_le (P : Type) (n : ℕ) :
    (quotientFactorOne P n).constantBits ≤ 2 := by
  rw [quotientFactorOne_constantBits]
  split <;> omega
theorem preparedFactorProduct_cost {R : Type u} [CommRing R]
    {P : Type} [Fintype P] (n : ℕ)
    (selectData : (Fin n ⊕ Fin n) → P) (fs : List (Fin n → P)) :
    (preparedFactorProduct.{u} R n selectData fs).cost =
      fs.length * (3 * (fastFullMultiplier.{u} n).cost + 2 * n) := by
  induction fs with
  | nil => simp [preparedFactorProduct, quotientFactorOne_cost]
  | cons f fs ih =>
      rw [preparedFactorProduct, Circuit.comp_cost, Circuit.pair_cost]
      simp only [Circuit.wire_cost, zero_add]
      simp [quotientFactorProductStep, preparedQuotientProduct_cost, ih]
      ring
theorem preparedFactorProduct_constantBits_le {R : Type u} [CommRing R]
    {P : Type} [Fintype P] (n : ℕ)
    (selectData : (Fin n ⊕ Fin n) → P) (fs : List (Fin n → P)) :
    (preparedFactorProduct.{u} R n selectData fs).constantBits ≤
      2 + fs.length * 3 * (fastFullMultiplier.{u} n).circuit.constantBits := by
  induction fs with
  | nil =>
      simpa [preparedFactorProduct] using quotientFactorOne_constantBits_le P n
  | cons f fs ih =>
      rw [preparedFactorProduct, Circuit.comp_constantBits]
      simp only [Circuit.constantBits]
      simp only [zero_add]
      have hstep : (quotientFactorProductStep n selectData f R).constantBits =
          3 * (fastFullMultiplier.{u} n).circuit.constantBits := by
        simp [quotientFactorProductStep, Circuit.constantBits,
          preparedQuotientProduct_constantBits]
      rw [hstep]
      calc
        _ ≤ (2 + fs.length * 3 * (fastFullMultiplier.{u} n).circuit.constantBits) +
            3 * (fastFullMultiplier.{u} n).circuit.constantBits :=
          Nat.add_le_add_right ih _
        _ = 2 + (fs.length + 1) * 3 * (fastFullMultiplier.{u} n).circuit.constantBits := by ring
theorem preparedFactorProduct_correct {R : Type u} [CommRing R]
    {P : Type}
    [Fintype P] (n : ℕ) (hn : 0 < n)
    (selectData : (Fin n ⊕ Fin n) → P) (fs : List (Fin n → P))
    (x : P → R)
    (hv : (Polynomial.X : Polynomial R) ^ n ∣
      1 - Polynomial.reflect n
        (monicPolynomial n (fun i => x (selectData (.inl i)))) *
        vectorPolynomial n (fun i => x (selectData (.inr i)))) :
    AdjoinRoot.mk (monicPolynomial n (fun i => x (selectData (.inl i))))
        (vectorPolynomial n ((preparedFactorProduct.{u} R n selectData fs).eval x)) =
      (fs.map fun f => AdjoinRoot.mk
        (monicPolynomial n (fun i => x (selectData (.inl i))))
        (vectorPolynomial n (fun i => x (f i)))).prod := by
  induction fs generalizing x hv with
  | nil =>
      change AdjoinRoot.mk (monicPolynomial n (fun i => x (selectData (.inl i))))
        (vectorPolynomial n ((quotientFactorOne P n).eval x)) = 1
      have hvec : (quotientFactorOne P n).eval x =
          (fun i : Fin n => if i.val = 0 then 1 else 0) := by
        funext i
        exact quotientFactorOne_eval P n x i
      rw [hvec, quotientFactorOne_vectorPolynomial n hn]
      simp
  | cons f fs ih =>
      let a : Fin n → R := fun i => x (selectData (.inl i))
      let v : Fin n → R := fun i => x (selectData (.inr i))
      let tail : Fin n → R := (preparedFactorProduct.{u} R n selectData fs).eval x
      let rhs : Bool × Fin n → R := fun j =>
        if j.1 then tail j.2 else x (f j.2)
      have hinput :
          (fun o => Sum.elim x tail (quotientFactorProductSelect n selectData f o)) =
            Sum.elim (Sum.elim a v) rhs := by
        funext z
        cases z with
        | inl d =>
            cases d with
            | inl i => rfl
            | inr i => rfl
        | inr j =>
            cases j with
            | mk b i => cases b <;> rfl
      have hresult :
          (preparedFactorProduct.{u} R n selectData (f :: fs)).eval x =
            (preparedQuotientProduct.{u} n).eval
              (Sum.elim (Sum.elim a v) rhs) := by
        funext i
        simp only [preparedFactorProduct, Circuit.eval_comp_function,
          Circuit.eval_pair_function, Circuit.eval_wire_function,
          quotientFactorProductStep, id_eq]
        rw [hinput]
      rw [hresult]
      have hpoly : vectorPolynomial n
          ((preparedQuotientProduct.{u} n).eval (Sum.elim (Sum.elim a v) rhs)) =
          (vectorPolynomial n (fun i => x (f i)) * vectorPolynomial n tail) %ₘ
            monicPolynomial n a := by
        simpa [a, v, rhs, tail] using preparedQuotientProduct_correct n a v rhs hv
      rw [hpoly, DivisionFree.PolynomialArithmetic.mk_modByMonic, map_mul]
      have htail := ih x (by simpa [a, v] using hv)
      simp only [List.map_cons, List.prod_cons]
      rw [htail]
end AlmostLinear
end
section
namespace AlmostLinear
open Polynomial DivisionFree DivisionFree.PolynomialArithmetic
open scoped BigOperators
universe u
abbrev DyadicFactorInput (n d : ℕ) := (Fin n ⊕ Fin n) ⊕ (Fin d × Fin n)
def dyadicFactorSelect (n d : ℕ) (i : Fin d) :
    ((Fin n ⊕ Fin n) ⊕ Fin n) → DyadicFactorInput n d :=
  Sum.elim Sum.inl (fun j => Sum.inr (i, j))
noncomputable def preparedDyadicFactor (n d : ℕ) (r ε : Fin d → ℕ) (i : Fin d) :
    Circuit (DyadicFactorInput n d) (Fin n) :=
  if ε i = 0 then quotientFactorOne (DyadicFactorInput n d) n else
    .comp (.wire (dyadicFactorSelect n d i))
      (.comp (preparedTargetPowers.{u} n (r i + 1))
        (.wire fun j => (⟨r i + if ε i = 2 then 1 else 0, by split <;> omega⟩, j)))
theorem preparedDyadicFactor_cost_le (n d : ℕ) (r ε : Fin d → ℕ) (i : Fin d) :
    (preparedDyadicFactor.{u} n d r ε i).cost ≤
      (r i + 1) * (3 * (fastFullMultiplier.{u} n).cost + 2 * n) := by
  by_cases he : ε i = 0
  · simp [preparedDyadicFactor, he, quotientFactorOne_cost]
  · simp [preparedDyadicFactor, he, preparedTargetPowers_cost]
theorem preparedDyadicFactor_constantBits_le (n d : ℕ) (r ε : Fin d → ℕ) (i : Fin d) :
    (preparedDyadicFactor.{u} n d r ε i).constantBits ≤
      2 + (r i + 1) * (3 * (fastFullMultiplier.{u} n).circuit.constantBits) := by
  by_cases he : ε i = 0
  · simp only [preparedDyadicFactor, he, if_true]
    exact (quotientFactorOne_constantBits_le _ _).trans (Nat.le_add_right _ _)
  · simp [preparedDyadicFactor, he, Circuit.constantBits, preparedTargetPowers_constantBits]
theorem preparedDyadicFactor_correct {R : Type u} [CommRing R]
    (n d : ℕ) (hn : 0 < n) (r ε : Fin d → ℕ) (i : Fin d) (hε : ε i < 3)
    (a v : Fin n → R) (b : Fin d × Fin n → R)
    (hv : (X : R[X]) ^ n ∣
      1 - Polynomial.reflect n (monicPolynomial n a) * vectorPolynomial n v) :
    AdjoinRoot.mk (monicPolynomial n a)
        (vectorPolynomial n ((preparedDyadicFactor.{u} n d r ε i).eval
          (Sum.elim (Sum.elim a v) b))) =
      AdjoinRoot.mk (monicPolynomial n a) (vectorPolynomial n (fun j => b (i, j))) ^
        (2 ^ r i * ε i) := by
  by_cases he : ε i = 0
  · have hvec : (quotientFactorOne (DyadicFactorInput n d) n).eval
        (Sum.elim (Sum.elim a v) b) = (fun j : Fin n => if j.val = 0 then 1 else 0) := by
      funext j
      exact quotientFactorOne_eval _ _ _ _
    simp only [preparedDyadicFactor, he, if_true, Nat.mul_zero, pow_zero]
    rw [hvec, quotientFactorOne_vectorPolynomial n hn, map_one]
  · have hin : (fun z => Sum.elim (Sum.elim a v) b (dyadicFactorSelect n d i z)) =
        Sum.elim (Sum.elim a v) (fun j => b (i, j)) := by
      funext z
      cases z <;> rfl
    let row : Fin (r i + 2) := ⟨r i + if ε i = 2 then 1 else 0, by split <;> omega⟩
    have hp := preparedTargetPowers_correct.{u} n (r i + 1) a v (fun j => b (i, j)) hv row
    simp only [preparedDyadicFactor, he, if_false, Circuit.eval_comp_function,
      Circuit.eval_wire_function, hin]
    change AdjoinRoot.mk (monicPolynomial n a)
      (vectorPolynomial n (fun j => (preparedTargetPowers.{u} n (r i + 1)).eval
        (Sum.elim (Sum.elim a v) (fun j => b (i, j))) (row, j))) = _
    rw [hp]
    congr 1
    have he12 : ε i = 1 ∨ ε i = 2 := by omega
    rcases he12 with he1 | he2
    · simp [row, he1]
    · simp [row, he2, pow_succ]
noncomputable def preparedDyadicFactors (n d : ℕ) (r ε : Fin d → ℕ) :
    Circuit (DyadicFactorInput n d) (Fin d × Fin n) :=
  .bundle (preparedDyadicFactor.{u} n d r ε)
theorem preparedDyadicFactors_cost_le (n d : ℕ) (r ε : Fin d → ℕ) :
    (preparedDyadicFactors.{u} n d r ε).cost ≤
      (∑ i : Fin d, (r i + 1)) * (3 * (fastFullMultiplier.{u} n).cost + 2 * n) := by
  rw [preparedDyadicFactors, Circuit.bundle_cost, Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ => preparedDyadicFactor_cost_le n d r ε i)
noncomputable def preparedDyadicProduct (R : Type u) [CommRing R]
    (n d : ℕ) (r ε : Fin d → ℕ) : Circuit (DyadicFactorInput n d) (Fin n) :=
  .comp (.pair (.wire Sum.inl) (preparedDyadicFactors.{u} n d r ε))
    (preparedFactorProduct R n Sum.inl
      (List.ofFn fun i : Fin d => fun j : Fin n => Sum.inr (i, j)))
theorem preparedDyadicProduct_cost_le (R : Type u) [CommRing R]
    (n d : ℕ) (r ε : Fin d → ℕ) :
    (preparedDyadicProduct R n d r ε).cost ≤
      ((∑ i : Fin d, (r i + 1)) + d) *
        (3 * (fastFullMultiplier.{u} n).cost + 2 * n) := by
  simp only [preparedDyadicProduct, Circuit.comp_cost, Circuit.pair_cost,
    Circuit.wire_cost, Nat.zero_add, preparedFactorProduct_cost, List.length_ofFn]
  calc
    _ ≤ (∑ i : Fin d, (r i + 1)) * (3 * (fastFullMultiplier.{u} n).cost + 2 * n) +
        d * (3 * (fastFullMultiplier.{u} n).cost + 2 * n) :=
      Nat.add_le_add_right (preparedDyadicFactors_cost_le n d r ε) _
    _ = _ := by ring
theorem preparedDyadicProduct_correct {R : Type u} [CommRing R]
    (n d : ℕ) (hn : 0 < n) (r ε : Fin d → ℕ) (hε : ∀ i, ε i < 3)
    (a v : Fin n → R) (b : Fin d × Fin n → R)
    (hv : (X : R[X]) ^ n ∣
      1 - Polynomial.reflect n (monicPolynomial n a) * vectorPolynomial n v) :
    AdjoinRoot.mk (monicPolynomial n a)
        (vectorPolynomial n ((preparedDyadicProduct R n d r ε).eval
          (Sum.elim (Sum.elim a v) b))) =
      ∏ i : Fin d,
        AdjoinRoot.mk (monicPolynomial n a) (vectorPolynomial n (fun j => b (i, j))) ^
          (2 ^ r i * ε i) := by
  let factors := (preparedDyadicFactors.{u} n d r ε).eval (Sum.elim (Sum.elim a v) b)
  have hp := preparedFactorProduct_correct n hn Sum.inl
    (List.ofFn fun i : Fin d => fun j : Fin n => Sum.inr (i, j))
    (Sum.elim (Sum.elim a v) factors) hv
  change AdjoinRoot.mk (monicPolynomial n a)
      (vectorPolynomial n ((preparedFactorProduct R n Sum.inl
        (List.ofFn fun i : Fin d => fun j : Fin n => Sum.inr (i, j))).eval
          (Sum.elim (Sum.elim a v) factors))) =
    ((List.ofFn fun i : Fin d => fun j : Fin n =>
      (Sum.inr (i, j) : DyadicFactorInput n d)).map fun f =>
        AdjoinRoot.mk (monicPolynomial n a) (vectorPolynomial n
          (fun j => Sum.elim (Sum.elim a v) factors (f j)))).prod at hp
  rw [List.map_ofFn, List.prod_ofFn] at hp
  simp only [preparedDyadicProduct, Circuit.eval_comp_function,
    Circuit.eval_pair_function, Circuit.eval_wire_function]
  change AdjoinRoot.mk (monicPolynomial n a)
    (vectorPolynomial n ((preparedFactorProduct R n Sum.inl
      (List.ofFn fun i : Fin d => fun j : Fin n => Sum.inr (i, j))).eval
        (Sum.elim (Sum.elim a v) factors))) = _
  refine hp.trans ?_
  apply Finset.prod_congr rfl
  intro i _
  simpa only [factors, preparedDyadicFactors, Function.comp_def, Sum.elim_inr,
    Circuit.eval_bundle] using
    preparedDyadicFactor_correct n d hn r ε i (hε i) a v b hv
noncomputable def dyadicProductCircuit (R : Type u) [CommRing R]
    (n d : ℕ) (r ε : Fin d → ℕ) :
    Circuit (Fin n ⊕ (Fin d × Fin n)) (Fin n) :=
  .comp (.pair (.comp (.wire Sum.inl) (monicPrepare.{u} n)) (.wire Sum.inr))
    (preparedDyadicProduct R n d r ε)
theorem dyadicProductCircuit_cost_le (R : Type u) [CommRing R]
    (n d : ℕ) (r ε : Fin d → ℕ) :
    (dyadicProductCircuit R n d r ε).cost ≤
      (fastSeriesInverse.{u} n).cost +
        ((∑ i : Fin d, (r i + 1)) + d) *
          (3 * (fastFullMultiplier.{u} n).cost + 2 * n) := by
  simp only [dyadicProductCircuit, Circuit.comp_cost, Circuit.pair_cost,
    Circuit.wire_cost, Nat.zero_add, Nat.add_zero, monicPrepare_cost]
  exact Nat.add_le_add_left (preparedDyadicProduct_cost_le R n d r ε) _
theorem dyadicProductCircuit_correct {R : Type u} [CommRing R]
    (n d : ℕ) (hn : 0 < n) (r ε : Fin d → ℕ) (hε : ∀ i, ε i < 3)
    (a : Fin n → R) (b : Fin d × Fin n → R) :
    AdjoinRoot.mk (monicPolynomial n a)
        (vectorPolynomial n ((dyadicProductCircuit R n d r ε).eval (Sum.elim a b))) =
      ∏ i : Fin d,
        AdjoinRoot.mk (monicPolynomial n a) (vectorPolynomial n (fun j => b (i, j))) ^
          (2 ^ r i * ε i) := by
  simp only [dyadicProductCircuit, Circuit.eval_comp_function,
    Circuit.eval_pair_function, Circuit.eval_wire_function, Sum.elim_inl,
    Sum.elim_inr, monicPrepare_eval]
  apply preparedDyadicProduct_correct n d hn r ε hε a _ b
  simpa only [monicPrepare_eval, Sum.elim_inr] using monicPrepare_inverse n a
end AlmostLinear
end


