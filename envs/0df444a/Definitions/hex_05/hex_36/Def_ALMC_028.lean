-- Prove2me | Definitions.hex_05.hex_36.Def_ALMC_028
-- name    : ALMC_028
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:23:37.20824+00:00
-- url     : https://prove2.me/theorems/0536fe6c-9b4c-5d8d-98c5-40e648117c2e
-- title:
--   Almost-linear modular composition library, part 028
-- statement:
--   Part `ALMC_028` of the formal library behind the uniform almost-linear modular-composition circuits (Zhou--Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings, Theorem 1.1): the authors' division-free arithmetic and almost-linear modular-composition Lean developments (ported to this Mathlib), flat platform circuits, postfix circuit programs and their polynomial-time generation, and computable mirrors of the circuit builders. It contains the modules `Solutions.AL.HenselCircuit`, `Solutions.AL.HenselSemantics`, `Solutions.AL.HenselCorrectness`, `Solutions.AL.HenselCost`, `Solutions.AL.HenselPositiveCost`, `Solutions.AL.HenselLinearity` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ALMC_012`, `Definitions.Def_ALMC_013`.
-- source:
--   Y. Zhou and M. Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings (Theorem 1.1); authors' Lean repositories almost-linear-modular-composition-lean and division-free-arithmetic-lean (Apache-2.0); modules listed in the description

import Mathlib.Tactic
import Definitions.hex_c1.hex_14.Def_ALMC_012
import Definitions.hex_f4.hex_9f.Def_ALMC_013

section
namespace AlmostLinear.Hensel
open DivisionFree
open scoped BigOperators
abbrev Block (n q : ℕ) := Fin n × Fin q
variable {P : Type}
def restrict (n q h : ℕ) (hh : h ≤ q) :
    Circuit (P ⊕ Block n q) (P ⊕ Block n h) :=
  .wire (Sum.map id fun i => (i.1, ⟨i.2.val, lt_of_lt_of_le i.2.isLt hh⟩))
def pad (n h q : ℕ) : Circuit (P ⊕ Block n h) (P ⊕ Block n q) :=
  .pair (.wire Sum.inl)
    (.comp (.bundle fun i : Fin n =>
      .comp (.wire fun j : Fin h => Sum.inr (i, j)) (resize h q))
      (.wire id))
def join (n q h : ℕ) (hh : h ≤ q) :
    Circuit (Block n h ⊕ Block n (q-h)) (Block n q) :=
  .wire fun i => if hi : i.2.val < h then .inl (i.1, ⟨i.2.val, hi⟩)
    else .inr (i.1, ⟨i.2.val-h, by have := i.2.isLt; omega⟩)
def residualHigh (n q h : ℕ) (hh : h ≤ q) :
    Circuit (Block n q ⊕ Block n q) (Block n (q-h)) :=
  .comp (.bundle fun i : Block n (q-h) =>
    let j : Block n q := (i.1, ⟨h+i.2.val, by have := i.2.isLt; omega⟩)
    Circuit.sum (.wire fun _ => .inl j) (Circuit.negative (.wire fun _ => .inr j)))
    (.wire fun i => (i, PUnit.unit))
@[simp] theorem restrict_cost (n q h : ℕ) (hh : h ≤ q) :
    (restrict (P := P) n q h hh).cost = 0 := rfl
@[simp] theorem pad_cost (n h q : ℕ) : (pad (P := P) n h q).cost = 0 := by
  simp [pad, resize_cost]
@[simp] theorem join_cost (n q h : ℕ) (hh : h ≤ q) : (join n q h hh).cost = 0 := rfl
@[simp] theorem residualHigh_cost (n q h : ℕ) (hh : h ≤ q) :
    (residualHigh n q h hh).cost = 2 * n * (q-h) := by
  simp [residualHigh, Fintype.card_prod, Block]
  ring
@[simp] theorem restrict_constantBits (n q h : ℕ) (hh : h ≤ q) :
    (restrict (P := P) n q h hh).constantBits = 0 := rfl
@[simp] theorem pad_constantBits (n h q : ℕ) :
    (pad (P := P) n h q).constantBits = 0 := by
  simp [pad, Circuit.constantBits, resize_constantBits]
@[simp] theorem join_constantBits (n q h : ℕ) (hh : h ≤ q) :
    (join n q h hh).constantBits = 0 := rfl
@[simp] theorem residualHigh_constantBits (n q h : ℕ) (hh : h ≤ q) :
    (residualHigh n q h hh).constantBits = 0 := by
  simp [residualHigh, Circuit.constantBits, Circuit.sum, Circuit.negative]
variable [Fintype P]
def step (n q h : ℕ) (hh : h ≤ q)
    (low : Circuit (P ⊕ Block n h) (Block n h))
    (high : Circuit (P ⊕ Block n (q-h)) (Block n (q-h)))
    (action : Circuit (P ⊕ Block n q) (Block n q)) :
    Circuit (P ⊕ Block n q) (Block n q) :=
  .comp (.pair (.wire id) (.comp (restrict n q h hh) low))
    (.comp
      (.pair (.wire id)
        (.comp (.wire (Sum.elim (fun p => .inl (.inl p)) Sum.inr))
          (.comp (pad n h q) action)))
      (.comp
        (.pair (.wire fun i : Block n h => .inl (.inr i))
          (.comp
            (.pair (.wire fun p => .inl (.inl (.inl p)))
              (.comp (.wire (Sum.elim (fun i => .inl (.inl (.inr i))) Sum.inr))
                (residualHigh n q h hh))) high))
        (join n q h hh)))
theorem step_cost (n q h : ℕ) (hh : h ≤ q)
    (low : Circuit (P ⊕ Block n h) (Block n h))
    (high : Circuit (P ⊕ Block n (q-h)) (Block n (q-h)))
    (action : Circuit (P ⊕ Block n q) (Block n q)) :
    (step n q h hh low high action).cost =
      low.cost + high.cost + action.cost + 2*n*(q-h) := by
  simp [step]
  omega
theorem step_constantBits (n q h : ℕ) (hh : h ≤ q)
    (low : Circuit (P ⊕ Block n h) (Block n h))
    (high : Circuit (P ⊕ Block n (q-h)) (Block n (q-h)))
    (action : Circuit (P ⊕ Block n q) (Block n q)) :
    (step n q h hh low high action).constantBits =
      low.constantBits + high.constantBits + action.constantBits := by
  simp [step, Circuit.constantBits]
  omega
def solve (n : ℕ) (base : Circuit (P ⊕ Block n 1) (Block n 1))
    (action : ∀ q, Circuit (P ⊕ Block n q) (Block n q))
    (q : ℕ) : Circuit (P ⊕ Block n q) (Block n q) :=
  if _hzero : q = 0 then .zero
  else if hone : q = 1 then hone ▸ base
  else step n q (q/2) (Nat.div_le_self q 2)
    (solve n base action (q/2)) (solve n base action (q-q/2)) (action q)
termination_by q
decreasing_by all_goals omega
@[simp] theorem solve_zero (n : ℕ)
    (base : Circuit (P ⊕ Block n 1) (Block n 1))
    (action : ∀ q, Circuit (P ⊕ Block n q) (Block n q)) :
    solve n base action 0 = .zero := by rw [solve]; simp
@[simp] theorem solve_one (n : ℕ)
    (base : Circuit (P ⊕ Block n 1) (Block n 1))
    (action : ∀ q, Circuit (P ⊕ Block n q) (Block n q)) :
    solve n base action 1 = base := by rw [solve]; simp
theorem solve_step (n q : ℕ) (hq : 2 ≤ q)
    (base : Circuit (P ⊕ Block n 1) (Block n 1))
    (action : ∀ q, Circuit (P ⊕ Block n q) (Block n q)) :
    solve n base action q = step n q (q/2) (Nat.div_le_self q 2)
      (solve n base action (q/2)) (solve n base action (q-q/2)) (action q) := by
  rw [solve, dif_neg (by omega), dif_neg (by omega)]
theorem solve_step_cost (n q : ℕ) (hq : 2 ≤ q)
    (base : Circuit (P ⊕ Block n 1) (Block n 1))
    (action : ∀ q, Circuit (P ⊕ Block n q) (Block n q)) :
    (solve n base action q).cost = (solve n base action (q/2)).cost +
      (solve n base action (q-q/2)).cost + (action q).cost + 2*n*(q-q/2) := by
  rw [solve_step n q hq, step_cost]
theorem solve_step_constantBits (n q : ℕ) (hq : 2 ≤ q)
    (base : Circuit (P ⊕ Block n 1) (Block n 1))
    (action : ∀ q, Circuit (P ⊕ Block n q) (Block n q)) :
    (solve n base action q).constantBits =
      (solve n base action (q/2)).constantBits +
      (solve n base action (q-q/2)).constantBits + (action q).constantBits := by
  rw [solve_step n q hq, step_constantBits]
end AlmostLinear.Hensel
end
section
namespace AlmostLinear.Hensel
open DivisionFree
variable {R : Type*} {P : Type} [CommRing R] {n q h : ℕ}
def lowBlock (hh : h ≤ q) (b : Block n q → R) : Block n h → R :=
  fun i => b (i.1, ⟨i.2.val, lt_of_lt_of_le i.2.isLt hh⟩)
def padBlock (q : ℕ) (x : Block n h → R) : Block n q → R :=
  fun i => if hi : i.2.val < h then x (i.1, ⟨i.2.val, hi⟩) else 0
def joinBlock (hh : h ≤ q) (x : Block n h → R) (y : Block n (q-h) → R) :
    Block n q → R :=
  fun i => if hi : i.2.val < h then x (i.1, ⟨i.2.val, hi⟩)
    else y (i.1, ⟨i.2.val-h, by have := i.2.isLt; omega⟩)
def highResidual (hh : h ≤ q) (b z : Block n q → R) : Block n (q-h) → R :=
  fun i => b (i.1, ⟨h+i.2.val, by have := i.2.isLt; omega⟩) -
    z (i.1, ⟨h+i.2.val, by have := i.2.isLt; omega⟩)
theorem restrict_eval (hh : h ≤ q) (d : P → R) (b : Block n q → R) :
    (restrict n q h hh).eval (Sum.elim d b) = Sum.elim d (lowBlock hh b) := by
  funext i
  cases i <;> rfl
theorem pad_eval (d : P → R) (x : Block n h → R) :
    (pad n h q).eval (Sum.elim d x) = Sum.elim d (padBlock q x) := by
  funext i
  cases i with
  | inl i => rfl
  | inr i => simp [pad, padBlock, resize_eval]
theorem join_eval (hh : h ≤ q) (x : Block n h → R) (y : Block n (q-h) → R) :
    (join n q h hh).eval (Sum.elim x y) = joinBlock hh x y := by
  funext i
  simp only [join, Circuit.eval_wire, joinBlock]
  split <;> rfl
theorem residualHigh_eval (hh : h ≤ q) (b z : Block n q → R) :
    (residualHigh n q h hh).eval (Sum.elim b z) = highResidual hh b z := by
  funext i
  simp [residualHigh, highResidual, sub_eq_add_neg]
variable [Fintype P]
theorem step_eval (hh : h ≤ q)
    (low : Circuit (P ⊕ Block n h) (Block n h))
    (high : Circuit (P ⊕ Block n (q-h)) (Block n (q-h)))
    (action : Circuit (P ⊕ Block n q) (Block n q))
    (d : P → R) (b : Block n q → R) :
    (step n q h hh low high action).eval (Sum.elim d b) =
      let x₀ := low.eval (Sum.elim d (lowBlock hh b))
      let z := action.eval (Sum.elim d (padBlock q x₀))
      joinBlock hh x₀ (high.eval (Sum.elim d (highResidual hh b z))) := by
  have wid {I : Type} (x : I → R) : (Circuit.wire id).eval x = x := rfl
  simp only [step, Circuit.eval_comp_function, Circuit.eval_pair_function,
    restrict_eval, wid]
  rw [show (Circuit.wire (Sum.elim (fun p : P => Sum.inl (Sum.inl p)) Sum.inr)).eval
      (Sum.elim (Sum.elim d b) (low.eval (Sum.elim d (lowBlock hh b)))) =
      Sum.elim d (low.eval (Sum.elim d (lowBlock hh b))) by
        funext i; cases i <;> rfl]
  rw [pad_eval]
  rw [show (Circuit.wire (Sum.elim
        (fun i : Block n q => Sum.inl (Sum.inl (Sum.inr i))) Sum.inr)).eval
      (Sum.elim (Sum.elim (Sum.elim d b) (low.eval (Sum.elim d (lowBlock hh b))))
        (action.eval (Sum.elim d (padBlock q (low.eval (Sum.elim d (lowBlock hh b))))))) =
      Sum.elim b (action.eval
        (Sum.elim d (padBlock q (low.eval (Sum.elim d (lowBlock hh b)))))) by
        funext i; cases i <;> rfl]
  rw [residualHigh_eval]
  convert join_eval hh (low.eval (Sum.elim d (lowBlock hh b)))
    (high.eval (Sum.elim d (highResidual hh b
      (action.eval (Sum.elim d (padBlock q (low.eval (Sum.elim d (lowBlock hh b))))))))) using 1
  rfl
end AlmostLinear.Hensel
end
section
namespace AlmostLinear.Hensel
open Polynomial Matrix DivisionFree DivisionFree.PolynomialArithmetic
open scoped BigOperators
variable {R : Type*} [CommRing R] {P : Type} {n q h : ℕ}
noncomputable def polynomialBlock (x : Block n q → R) : Fin n → R[X] :=
  fun i => vectorPolynomial q (fun j => x (i, j))
theorem polynomialBlock_coeff (x : Block n q → R) (i : Fin n) (j : Fin q) :
    (polynomialBlock x i).coeff j.val = x (i, j) :=
  vectorPolynomial_coeff_of_lt q j.val _ j.isLt
theorem polynomialBlock_low (hh : h ≤ q) (x : Block n q → R) (i : Fin n) :
    polynomialBlock (lowBlock hh x) i = polynomialBlock x i %ₘ (X ^ h) := by
  apply Polynomial.ext
  intro k
  rw [modByMonic_X_pow_coeff]
  by_cases hk : k < h
  · simp [polynomialBlock, vectorPolynomial_coeff_of_lt, hk, lowBlock,
      lt_of_lt_of_le hk hh]
  · rw [if_neg hk]
    exact vectorPolynomial_coeff_eq_zero_of_ge h k _ (by omega)
theorem polynomialBlock_pad (hh : h ≤ q) (x : Block n h → R) :
    polynomialBlock (padBlock q x) = polynomialBlock x := by
  funext i
  have heq : (fun j : Fin q => padBlock q x (i, j)) =
      (resize h q).eval (fun j => x (i, j)) := by
    funext j
    simp [padBlock, resize_eval]
  change vectorPolynomial q (fun j => padBlock q x (i, j)) = _
  rw [heq]
  exact vectorPolynomial_resize_eq_of_le hh (fun j => x (i, j))
theorem polynomialBlock_join (hh : h ≤ q)
    (x : Block n h → R) (y : Block n (q-h) → R) :
    polynomialBlock (joinBlock hh x y) =
      polynomialBlock x + (X ^ h : R[X]) • polynomialBlock y := by
  funext i
  exact vectorPolynomial_split hh (fun j => x (i, j)) (fun j => y (i, j))
def Solves (G : Matrix (Fin n) (Fin n) R[X]) (b x : Block n q → R) : Prop :=
  ∀ i, (X : R[X]) ^ q ∣ polynomialBlock b i - (G *ᵥ polynomialBlock x) i
theorem solves_low_residual (G : Matrix (Fin n) (Fin n) R[X])
    (hh : h ≤ q) (b : Block n q → R) (x : Block n h → R)
    (hx : Solves G (lowBlock hh b) x) (i : Fin n) :
    (X : R[X]) ^ h ∣ polynomialBlock b i - (G *ᵥ polynomialBlock x) i := by
  apply X_pow_dvd_iff.mpr
  intro k hk
  have hk' := X_pow_dvd_iff.mp (hx i) k hk
  rw [Polynomial.coeff_sub, polynomialBlock_low,
    modByMonic_X_pow_coeff, if_pos hk] at hk'
  simpa only [Polynomial.coeff_sub] using hk'
theorem polynomialBlock_residual (G : Matrix (Fin n) (Fin n) R[X])
    (hh : h ≤ q) (action : Circuit (P ⊕ Block n q) (Block n q))
    (d : P → R) (b : Block n q → R) (x : Block n h → R)
    (ha : ∀ v i j, action.eval (Sum.elim d v) (i, j) =
      ((G *ᵥ polynomialBlock v) i).coeff j.val) (i : Fin n) :
    polynomialBlock (highResidual hh b (action.eval (Sum.elim d (padBlock q x)))) i =
      precisionTail h q (polynomialBlock b i - (G *ᵥ polynomialBlock x) i) := by
  apply Polynomial.ext
  intro k
  rw [precisionTail_coeff]
  by_cases hk : k < q-h
  · rw [if_pos hk]
    rw [polynomialBlock, vectorPolynomial_coeff_of_lt _ k _ hk]
    dsimp only [highResidual]
    rw [ha, polynomialBlock_pad hh, Polynomial.coeff_sub]
    rw [polynomialBlock, vectorPolynomial_coeff_of_lt q (h+k) _ (by omega)]
  · rw [if_neg hk]
    exact vectorPolynomial_coeff_eq_zero_of_ge (q-h) k _ (by omega)
variable [Fintype P]
theorem step_correct (G : Matrix (Fin n) (Fin n) R[X]) (hh : h ≤ q)
    (low : Circuit (P ⊕ Block n h) (Block n h))
    (high : Circuit (P ⊕ Block n (q-h)) (Block n (q-h)))
    (action : Circuit (P ⊕ Block n q) (Block n q)) (d : P → R)
    (hlow : ∀ b, Solves G b (low.eval (Sum.elim d b)))
    (hhigh : ∀ b, Solves G b (high.eval (Sum.elim d b)))
    (ha : ∀ v i j, action.eval (Sum.elim d v) (i, j) =
      ((G *ᵥ polynomialBlock v) i).coeff j.val)
    (b : Block n q → R) : Solves G b ((step n q h hh low high action).eval (Sum.elim d b)) := by
  let x₀ := low.eval (Sum.elim d (lowBlock hh b))
  let r := highResidual hh b (action.eval (Sum.elim d (padBlock q x₀)))
  let x₁ := high.eval (Sum.elim d r)
  have hx₀ := hlow (lowBlock hh b)
  have hx₁ := hhigh r
  have hr (i : Fin n) : polynomialBlock r i =
      precisionTail h q (polynomialBlock b i - (G *ᵥ polynomialBlock x₀) i) :=
    polynomialBlock_residual G hh action d b x₀ ha i
  rw [step_eval]
  change Solves G b (joinBlock hh x₀ x₁)
  intro i
  have hres := solves_low_residual G hh b x₀ hx₀ i
  have hfirst := precision_tail_reconstruct hh _ hres
  change (X : R[X]) ^ q ∣ polynomialBlock b i - (G *ᵥ polynomialBlock x₀) i -
    X ^ h * precisionTail h q (polynomialBlock b i - (G *ᵥ polynomialBlock x₀) i) at hfirst
  rw [← hr i] at hfirst
  have hsecond : (X : R[X]) ^ q ∣ X ^ h *
      (polynomialBlock r i - (G *ᵥ polynomialBlock x₁) i) := by
    have hp : (X : R[X]) ^ q = X ^ h * X ^ (q-h) := by
      rw [← pow_add, Nat.add_sub_of_le hh]
    rw [hp]
    exact mul_dvd_mul_left _ (hx₁ i)
  have hsum := dvd_add hfirst hsecond
  rw [polynomialBlock_join hh, Matrix.mulVec_add, Matrix.mulVec_smul]
  convert hsum using 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring
theorem solve_correct (G : Matrix (Fin n) (Fin n) R[X])
    (base : Circuit (P ⊕ Block n 1) (Block n 1))
    (action : ∀ q, Circuit (P ⊕ Block n q) (Block n q)) (d : P → R)
    (hb : ∀ b, Solves G b (base.eval (Sum.elim d b)))
    (ha : ∀ q v i j, (action q).eval (Sum.elim d v) (i, j) =
      ((G *ᵥ polynomialBlock v) i).coeff j.val)
    (q : ℕ) (b : Block n q → R) :
    Solves G b ((solve n base action q).eval (Sum.elim d b)) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hz : q = 0
    · subst q
      intro i
      simp
    by_cases ho : q = 1
    · subst q
      simpa only [solve_one] using hb b
    have hq : 2 ≤ q := by omega
    rw [solve_step n q hq]
    apply step_correct G (Nat.div_le_self q 2) _ _ _ d
    · exact fun v => ih (q/2) (by omega) v
    · exact fun v => ih (q-q/2) (by omega) v
    · exact ha q
end AlmostLinear.Hensel
end
section
namespace AlmostLinear.Hensel
open DivisionFree
variable {P : Type} [Fintype P]
theorem solve_cost_le (n q K : ℕ)
    (base : Circuit (P ⊕ Block n 1) (Block n 1))
    (action : ∀ j, Circuit (P ⊕ Block n j) (Block n j))
    (haction : ∀ j ≤ q, (action j).cost ≤ K * j) :
    (solve n base action q).cost ≤
      q * (base.cost + (K + 2 * n) * Nat.clog 2 q) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
      by_cases hzero : q = 0
      · subst q
        simp [solve_zero]
      · by_cases hone : q = 1
        · subst q
          have hclog : Nat.clog 2 1 = 0 := by simp
          simp [solve_one, hclog]
        · have hq : 2 ≤ q := by omega
          have hsplit := PrecisionTree.split_clog_lt q hq
          have hleftlt : q / 2 < q := by omega
          have hrightlt : q - q / 2 < q := by omega
          have hleftAction : ∀ j ≤ q / 2, (action j).cost ≤ K * j := by
            intro j hj
            exact haction j (by omega)
          have hrightAction : ∀ j ≤ q - q / 2, (action j).cost ≤ K * j := by
            intro j hj
            exact haction j (by omega)
          have hleft := ih (q / 2) hleftlt hleftAction
          have hright := ih (q - q / 2) hrightlt hrightAction
          have hleftdepth : Nat.clog 2 (q / 2) ≤ Nat.clog 2 q - 1 := by omega
          have hrightdepth : Nat.clog 2 (q - q / 2) ≤ Nat.clog 2 q - 1 := by omega
          have hstep := solve_step_cost n q hq base action
          have hact := haction q le_rfl
          have hrem : 2 * n * (q - q / 2) ≤ 2 * n * q :=
            Nat.mul_le_mul_left (2 * n) (by omega)
          have htoll : (action q).cost + 2 * n * (q - q / 2) ≤ (K + 2 * n) * q := by
            calc
              _ ≤ K * q + 2 * n * q := Nat.add_le_add hact hrem
              _ = (K + 2 * n) * q := by ring
          rw [hstep]
          calc
            (solve n base action (q / 2)).cost +
                (solve n base action (q - q / 2)).cost +
                (action q).cost + 2 * n * (q - q / 2) ≤
                (q / 2) * (base.cost + (K + 2 * n) * (Nat.clog 2 q - 1)) +
                (q - q / 2) * (base.cost + (K + 2 * n) * (Nat.clog 2 q - 1)) +
                (K + 2 * n) * q := by
              have hl := hleft.trans (Nat.mul_le_mul_left (q / 2)
                (Nat.add_le_add_left (Nat.mul_le_mul_left (K + 2 * n) hleftdepth)
                  base.cost))
              have hr := hright.trans (Nat.mul_le_mul_left (q - q / 2)
                (Nat.add_le_add_left (Nat.mul_le_mul_left (K + 2 * n) hrightdepth)
                  base.cost))
              omega
            _ = q * (base.cost + (K + 2 * n) * Nat.clog 2 q) := by
              rw [← Nat.add_mul, Precision.split_sum]
              have hd : Nat.clog 2 q - 1 + 1 = Nat.clog 2 q := by omega
              calc
                _ = q * (base.cost + (K + 2 * n) * (Nat.clog 2 q - 1 + 1)) := by ring
                _ = _ := by rw [hd]
theorem solve_constantBits_le (n q K : ℕ)
    (base : Circuit (P ⊕ Block n 1) (Block n 1))
    (action : ∀ j, Circuit (P ⊕ Block n j) (Block n j))
    (haction : ∀ j ≤ q, (action j).constantBits ≤ K * j) :
    (solve n base action q).constantBits ≤
      q * (base.constantBits + K * Nat.clog 2 q) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
      by_cases hzero : q = 0
      · subst q
        simp [solve_zero, Circuit.constantBits]
      · by_cases hone : q = 1
        · subst q
          have hclog : Nat.clog 2 1 = 0 := by simp
          simp [solve_one, hclog]
        · have hq : 2 ≤ q := by omega
          have hsplit := PrecisionTree.split_clog_lt q hq
          have hleftlt : q / 2 < q := by omega
          have hrightlt : q - q / 2 < q := by omega
          have hleftAction : ∀ j ≤ q / 2, (action j).constantBits ≤ K * j := by
            intro j hj
            exact haction j (by omega)
          have hrightAction : ∀ j ≤ q - q / 2, (action j).constantBits ≤ K * j := by
            intro j hj
            exact haction j (by omega)
          have hleft := ih (q / 2) hleftlt hleftAction
          have hright := ih (q - q / 2) hrightlt hrightAction
          have hleftdepth : Nat.clog 2 (q / 2) ≤ Nat.clog 2 q - 1 := by omega
          have hrightdepth : Nat.clog 2 (q - q / 2) ≤ Nat.clog 2 q - 1 := by omega
          have hact := haction q le_rfl
          rw [solve_step_constantBits n q hq base action]
          calc
            (solve n base action (q / 2)).constantBits +
                (solve n base action (q - q / 2)).constantBits +
                (action q).constantBits ≤
                (q / 2) * (base.constantBits + K * (Nat.clog 2 q - 1)) +
                (q - q / 2) * (base.constantBits + K * (Nat.clog 2 q - 1)) + K * q := by
              have hl := hleft.trans (Nat.mul_le_mul_left (q / 2)
                (Nat.add_le_add_left (Nat.mul_le_mul_left K hleftdepth) base.constantBits))
              have hr := hright.trans (Nat.mul_le_mul_left (q - q / 2)
                (Nat.add_le_add_left (Nat.mul_le_mul_left K hrightdepth) base.constantBits))
              omega
            _ = q * (base.constantBits + K * Nat.clog 2 q) := by
              rw [← Nat.add_mul, Precision.split_sum]
              have hd : Nat.clog 2 q - 1 + 1 = Nat.clog 2 q := by omega
              calc
                _ = q * (base.constantBits + K * (Nat.clog 2 q - 1 + 1)) := by ring
                _ = _ := by rw [hd]
end AlmostLinear.Hensel
end
section
namespace AlmostLinear.Hensel
open DivisionFree
variable {P : Type} [Fintype P]
theorem solve_constantBits_le_positive (n q K : ℕ)
    (base : Circuit (P ⊕ Block n 1) (Block n 1))
    (action : ∀ j, Circuit (P ⊕ Block n j) (Block n j))
    (haction : ∀ j, 0 < j → j ≤ q → (action j).constantBits ≤ K * j) :
    (solve n base action q).constantBits ≤
      q * (base.constantBits + K * Nat.clog 2 q) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
      by_cases hzero : q = 0
      · subst q
        simp [solve_zero, Circuit.constantBits]
      · by_cases hone : q = 1
        · subst q
          have hclog : Nat.clog 2 1 = 0 := by simp
          simp [solve_one, hclog]
        · have hq : 2 ≤ q := by omega
          have hsplit := PrecisionTree.split_clog_lt q hq
          have hleftlt : q / 2 < q := by omega
          have hrightlt : q - q / 2 < q := by omega
          have hleftpos : 0 < q / 2 := by omega
          have hrightpos : 0 < q - q / 2 := by omega
          have hleftAction : ∀ j, 0 < j → j ≤ q / 2 →
              (action j).constantBits ≤ K * j := by
            intro j hj0 hj
            exact haction j hj0 (by omega)
          have hrightAction : ∀ j, 0 < j → j ≤ q - q / 2 →
              (action j).constantBits ≤ K * j := by
            intro j hj0 hj
            exact haction j hj0 (by omega)
          have hleft := ih (q / 2) hleftlt hleftAction
          have hright := ih (q - q / 2) hrightlt hrightAction
          have hleftdepth : Nat.clog 2 (q / 2) ≤ Nat.clog 2 q - 1 := by
            have h := hsplit.1
            omega
          have hrightdepth : Nat.clog 2 (q - q / 2) ≤ Nat.clog 2 q - 1 := by
            have h := hsplit.2
            omega
          have hact := haction q (by omega) le_rfl
          rw [solve_step_constantBits n q hq base action]
          calc
            (solve n base action (q / 2)).constantBits +
                (solve n base action (q - q / 2)).constantBits +
                (action q).constantBits ≤
                (q / 2) * (base.constantBits + K * (Nat.clog 2 q - 1)) +
                (q - q / 2) * (base.constantBits + K * (Nat.clog 2 q - 1)) + K * q := by
              have hl := hleft.trans (Nat.mul_le_mul_left (q / 2)
                (Nat.add_le_add_left (Nat.mul_le_mul_left K hleftdepth) base.constantBits))
              have hr := hright.trans (Nat.mul_le_mul_left (q - q / 2)
                (Nat.add_le_add_left (Nat.mul_le_mul_left K hrightdepth) base.constantBits))
              omega
            _ = q * (base.constantBits + K * Nat.clog 2 q) := by
              rw [← Nat.add_mul, Precision.split_sum]
              have hd : Nat.clog 2 q - 1 + 1 = Nat.clog 2 q := by omega
              calc
                _ = q * (base.constantBits + K * (Nat.clog 2 q - 1 + 1)) := by ring
                _ = _ := by rw [hd]
end AlmostLinear.Hensel
end
section
namespace AlmostLinear.Hensel
open DivisionFree
variable {R : Type*} [CommRing R] {P : Type} [Fintype P] {n q h : ℕ}
theorem lowBlock_add (hh : h ≤ q) (b₁ b₂ : Block n q → R) :
    lowBlock hh (b₁ + b₂) = lowBlock hh b₁ + lowBlock hh b₂ := by
  funext i
  simp [lowBlock]
theorem lowBlock_smul (hh : h ≤ q) (c : R) (b : Block n q → R) :
    lowBlock hh (c • b) = c • lowBlock hh b := by
  funext i
  simp [lowBlock]
theorem padBlock_add (x y : Block n h → R) :
    padBlock q (x + y) = padBlock q x + padBlock q y := by
  funext i
  by_cases hi : i.2.val < h <;> simp [padBlock, hi]
theorem padBlock_smul (c : R) (x : Block n h → R) :
    padBlock q (c • x) = c • padBlock q x := by
  funext i
  by_cases hi : i.2.val < h <;> simp [padBlock, hi]
theorem highResidual_add (hh : h ≤ q) (b₁ b₂ z₁ z₂ : Block n q → R) :
    highResidual hh (b₁ + b₂) (z₁ + z₂) =
      highResidual hh b₁ z₁ + highResidual hh b₂ z₂ := by
  funext i
  simp [highResidual]
  ring
theorem highResidual_smul (hh : h ≤ q) (c : R) (b z : Block n q → R) :
    highResidual hh (c • b) (c • z) = c • highResidual hh b z := by
  funext i
  simp [highResidual]
  ring
theorem joinBlock_add (hh : h ≤ q) (x₁ x₂ : Block n h → R)
    (y₁ y₂ : Block n (q-h) → R) :
    joinBlock hh (x₁ + x₂) (y₁ + y₂) =
      joinBlock hh x₁ y₁ + joinBlock hh x₂ y₂ := by
  funext i
  by_cases hi : i.2.val < h <;> simp [joinBlock, hi]
theorem joinBlock_smul (hh : h ≤ q) (c : R)
    (x : Block n h → R) (y : Block n (q-h) → R) :
    joinBlock hh (c • x) (c • y) = c • joinBlock hh x y := by
  funext i
  by_cases hi : i.2.val < h <;> simp [joinBlock, hi]
theorem step_add_of_components (hh : h ≤ q)
    (low : Circuit (P ⊕ Block n h) (Block n h))
    (high : Circuit (P ⊕ Block n (q-h)) (Block n (q-h)))
    (action : Circuit (P ⊕ Block n q) (Block n q))
    (d : P → R)
    (hlow : ∀ b₁ b₂, low.eval (Sum.elim d (b₁ + b₂)) =
      low.eval (Sum.elim d b₁) + low.eval (Sum.elim d b₂))
    (hhigh : ∀ b₁ b₂, high.eval (Sum.elim d (b₁ + b₂)) =
      high.eval (Sum.elim d b₁) + high.eval (Sum.elim d b₂))
    (haction : ∀ v₁ v₂, action.eval (Sum.elim d (v₁ + v₂)) =
      action.eval (Sum.elim d v₁) + action.eval (Sum.elim d v₂))
    (b₁ b₂ : Block n q → R) :
    (step n q h hh low high action).eval (Sum.elim d (b₁ + b₂)) =
      (step n q h hh low high action).eval (Sum.elim d b₁) +
        (step n q h hh low high action).eval (Sum.elim d b₂) := by
  simp only [step_eval]
  rw [lowBlock_add, hlow, padBlock_add, haction, highResidual_add, hhigh,
    joinBlock_add]
theorem step_smul_of_components (hh : h ≤ q)
    (low : Circuit (P ⊕ Block n h) (Block n h))
    (high : Circuit (P ⊕ Block n (q-h)) (Block n (q-h)))
    (action : Circuit (P ⊕ Block n q) (Block n q))
    (d : P → R)
    (hlow : ∀ (c : R) (b : Block n h → R), low.eval (Sum.elim d (c • b)) =
      c • low.eval (Sum.elim d b))
    (hhigh : ∀ (c : R) (b : Block n (q-h) → R), high.eval (Sum.elim d (c • b)) =
      c • high.eval (Sum.elim d b))
    (haction : ∀ (c : R) (v : Block n q → R), action.eval (Sum.elim d (c • v)) =
      c • action.eval (Sum.elim d v))
    (c : R) (b : Block n q → R) :
    (step n q h hh low high action).eval (Sum.elim d (c • b)) =
      c • (step n q h hh low high action).eval (Sum.elim d b) := by
  simp only [step_eval]
  rw [lowBlock_smul, hlow, padBlock_smul, haction, highResidual_smul, hhigh,
    joinBlock_smul]
variable {n : ℕ}
theorem solve_add_of_components
    (base : Circuit (P ⊕ Block n 1) (Block n 1))
    (action : ∀ q, Circuit (P ⊕ Block n q) (Block n q))
    (d : P → R)
    (hbase : ∀ (b₁ b₂ : Block n 1 → R), base.eval (Sum.elim d (b₁ + b₂)) =
      base.eval (Sum.elim d b₁) + base.eval (Sum.elim d b₂))
    (haction : ∀ (q : ℕ) (v₁ v₂ : Block n q → R), (action q).eval (Sum.elim d (v₁ + v₂)) =
      (action q).eval (Sum.elim d v₁) + (action q).eval (Sum.elim d v₂))
    (q : ℕ) (b₁ b₂ : Block n q → R) :
    (solve n base action q).eval (Sum.elim d (b₁ + b₂)) =
      (solve n base action q).eval (Sum.elim d b₁) +
        (solve n base action q).eval (Sum.elim d b₂) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hz : q = 0
    · subst q
      funext ij
      exact Fin.elim0 ij.2
    by_cases ho : q = 1
    · subst q
      simpa only [solve_one] using hbase b₁ b₂
    have hq : 2 ≤ q := by omega
    rw [solve_step n q hq base action]
    apply step_add_of_components (Nat.div_le_self q 2)
    · intro x y
      exact ih (q / 2) (by omega) x y
    · intro x y
      exact ih (q - q / 2) (by omega) x y
    · exact haction q
theorem solve_smul_of_components
    (base : Circuit (P ⊕ Block n 1) (Block n 1))
    (action : ∀ q, Circuit (P ⊕ Block n q) (Block n q))
    (d : P → R)
    (hbase : ∀ (c : R) (b : Block n 1 → R), base.eval (Sum.elim d (c • b)) =
      c • base.eval (Sum.elim d b))
    (haction : ∀ (q : ℕ) (c : R) (v : Block n q → R), (action q).eval (Sum.elim d (c • v)) =
      c • (action q).eval (Sum.elim d v))
    (q : ℕ) : ∀ (c : R) (b : Block n q → R),
    (solve n base action q).eval (Sum.elim d (c • b)) =
      c • (solve n base action q).eval (Sum.elim d b) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro c b
    by_cases hz : q = 0
    · subst q
      funext ij
      exact Fin.elim0 ij.2
    by_cases ho : q = 1
    · subst q
      simpa only [solve_one] using hbase c b
    have hq : 2 ≤ q := by omega
    rw [solve_step n q hq base action]
    apply step_smul_of_components (Nat.div_le_self q 2)
    · intro c' x
      exact ih (q / 2) (by omega) c' x
    · intro c' x
      exact ih (q - q / 2) (by omega) c' x
    · exact haction q
end AlmostLinear.Hensel
end


