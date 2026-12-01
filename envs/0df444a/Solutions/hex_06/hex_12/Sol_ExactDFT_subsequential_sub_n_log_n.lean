-- Prove2me | solution 1 for ExactDFT.subsequential_sub_n_log_n
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T18:44:54.52138+00:00
-- url     : https://prove2.me/submissions/c3f0bb7a-290c-4193-8649-0beb999394c4

/- The proof of OAI.ExactFourier.main_theorem and its six related proofs are replayed from accepted Prove2Me submissions by dbenbenn under Apache-2.0. The scalar-to-binary circuit transfer was verified separately. -/
import Mathlib
import Definitions.hex_50.hex_e1.Def_ExactFourier
import Definitions.hex_97.hex_95.Def_OAIQWEXF000
import Definitions.hex_30.hex_2a.Def_ExactDFT_CircuitModel

section -- LegacyMergedReplay


section -- 9d4678a6-7e1c-452d-af52-ed387ee42ede


section
-- module Solutions.OAIQW_ExactFourier.PortMatrices
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

universe fourierU1 fourierU2

section

namespace ExactFourier

theorem rectangularShear_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (G H : Matrix ι κ ℂ) :
    rectangularShear G * rectangularShear H = rectangularShear (G + H) := by
  simp [rectangularShear, Matrix.fromBlocks_multiply, add_comm]

theorem rectangularShear_inv {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (G : Matrix ι κ ℂ) :
    (rectangularShear G)⁻¹ = rectangularShear (-G) := by
  apply Matrix.inv_eq_right_inv
  rw [rectangularShear_mul]
  simp [rectangularShear, ← Matrix.fromBlocks_one]

end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.LinearDAG
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier

/-- Literal semantics of DAG composition, including preservation of every existing value. -/
theorem Program.eval_append {n m k l : ℕ} (p : Program n k) (q : Program m l)
    (f : Fin (m + 1) → Fin (n + 1 + k)) (x : Fin n → ℂ) (y : Fin m → ℂ)
    (hf : ∀ (i : Fin (m + 1)), p.eval x (f i) = (Fin.snoc y 0 : Fin (m + 1) → ℂ) i) :
    (∀ j, (p.append f q).eval x (keepIndex j) = p.eval x j) ∧
    (∀ i, (p.append f q).eval x (appendIndex f i) = q.eval y i) := by
  induction q with
  | nil =>
      constructor
      · intro j; rfl
      · intro i; simpa [Program.append, Program.eval] using hf i
  | @step l q g ih =>
      constructor
      · intro j
        simp only [Program.append, Program.eval, keepIndex_succ, Fin.snoc_castSucc]
        exact ih.1 j
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · calc
            _ = (p.append f (q.step g)).eval x (Fin.last (n + 1 + (k + l))) :=
              congrArg ((p.append f (q.step g)).eval x) (appendIndex_last f)
            _ = _ := by
              simp only [Program.append, Program.eval, Nat.add_eq, Fin.snoc_last, Gate.eval_map]
              congr 1
              funext j
              exact ih.2 j
        · simp only [appendIndex_castSucc, Program.append, Program.eval, Fin.snoc_castSucc]
          exact ih.2 j

theorem Program.eval_zero {n k : ℕ} (p : Program n k) (x : Fin n → ℂ) :
    p.eval x ⟨n, by omega⟩ = 0 := by
  induction p with
  | nil => exact Fin.snoc_last _ _
  | @step k p g ih =>
      change (Fin.snoc (p.eval x) (g.eval (p.eval x)) : Fin (n + 1 + k + 1) → ℂ)
        (Fin.castSucc (⟨n, by omega⟩ : Fin (n + 1 + k))) = 0
      rw [Fin.snoc_castSucc, ih]

theorem LinearDAG.eval_comp {n a b : ℕ} (D : LinearDAG a b) (C : LinearDAG n a)
    (x : Fin n → ℂ) : (D.comp C).eval x = D.eval (C.eval x) := by
  have hf : ∀ (i : Fin (a + 1)), C.program.eval x
      ((Fin.snoc C.outputs (⟨n, by omega⟩ : Fin (n + 1 + C.size)) :
        Fin (a + 1) → Fin (n + 1 + C.size)) i) =
      (Fin.snoc (C.eval x) 0 : Fin (a + 1) → ℂ) i := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using C.program.eval_zero x
    · simp [LinearDAG.eval]
  have he := C.program.eval_append D.program (Fin.snoc C.outputs ⟨n, by omega⟩) x (C.eval x) hf
  funext i
  exact he.2 (D.outputs i)

end ExactFourier

namespace ExactFourier

theorem LinearDAG.eval_layer {n a : ℕ} (g : Fin a → Gate (n + 1))
    (x : Fin n → ℂ) : (LinearDAG.layer g).eval x = fun i => (g i).eval (Fin.snoc x 0) := by
  funext i
  exact (Program.nil.eval_emit g x).2 i

end ExactFourier

namespace ExactFourier

private theorem foldColumns_size {n a : ℕ} (G : Matrix (Fin a) (Fin n) ℂ)
    (L : List (Fin n)) (C : LinearDAG n a) :
    (L.foldl (fun C j => C.addColumn j (fun i => G i j)) C).size =
      C.size + 2 * a * L.length := by
  induction L generalizing C with
  | nil => simp
  | cons j L ih =>
      rw [List.foldl_cons, ih]
      simp only [LinearDAG.addColumn, List.length_cons]
      ring

@[simp] theorem LinearDAG.size_matrix {n a : ℕ} (G : Matrix (Fin a) (Fin n) ℂ) :
    (LinearDAG.matrix n a G).size = 2 * a * n := by
  simp [LinearDAG.matrix, foldColumns_size, LinearDAG.wires]

end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.StreamSeries
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/-! The same exact tensor index for scalar, polynomial, and series matrices.
The zero tensor power has one coordinate and is identity. -/
namespace ExactFourier
open scoped Kronecker BigOperators
open Triangular TensorTools
namespace TensorAxis

variable {α : Type} [Fintype α] [DecidableEq α]
variable {R S : Type} [CommSemiring R] [CommSemiring S]

theorem mul_power
    {α : Type} [Fintype α] [DecidableEq α] {R : Type} [CommSemiring R] (A B : Matrix α α R) (k : ℕ) :
    power A k * power B k = power (A*B) k := by
  induction k with
  | zero => simp [power]
  | succ k ih =>
    change (power A k ⊗ₖ A) * (power B k ⊗ₖ B) = _
    rw [← Matrix.mul_kronecker_mul,ih]
    rfl

end TensorAxis
end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.CircuitExtensions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier

theorem Program.eval_original {n k : ℕ} (p : Program n k) (x : Fin n → ℂ)
    (i : Fin (n+1)) : p.eval x (Fin.castAdd k i) = (Fin.snoc x 0 : Fin (n+1) → ℂ) i := by
  induction p with
  | nil => rfl
  | @step k p g ih =>
      change (Fin.snoc (p.eval x) (g.eval (p.eval x)) : Fin (n+1+k+1) → ℂ)
        (Fin.castSucc (Fin.castAdd k i)) = _
      rw [Fin.snoc_castSucc]
      exact ih

theorem LinearDAG.eval_fanout {n a b : ℕ}
    (C : LinearDAG n a) (D : LinearDAG n b) (x : Fin n → ℂ) :
    (C.fanout D).eval x = Fin.addCases (C.eval x) (D.eval x) := by
  have h := C.program.eval_append D.program (Fin.castAdd C.size) x x
    (fun i => C.program.eval_original x i)
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [LinearDAG.eval, LinearDAG.fanout, Fin.addCases_left] using h.1 (C.outputs j)
  · simpa only [LinearDAG.eval, LinearDAG.fanout, Fin.addCases_right] using h.2 (D.outputs j)

theorem LinearDAG.eval_withInputs {m n a : ℕ} (C : LinearDAG n a)
    (f : Fin n → Fin m) (x : Fin m → ℂ) : (C.withInputs f).eval x = C.eval (x ∘ f) := by
  rw [LinearDAG.withInputs, LinearDAG.eval_comp, LinearDAG.eval_wires]
  congr 1
  funext i
  simp only [Fin.snoc_castSucc, Function.comp_apply]

end ExactFourier

end

section
/-! Finite-index wrappers for the exact charged DAG model. These are used for the
state-clearing tensor-axis maps in the cascade and coefficient boundary cost. -/
namespace ExactFourier
open scoped BigOperators Kronecker

namespace TypedDAG
variable {ι κ τ υ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype υ]

@[simp] theorem eval_comp (D : TypedDAG κ τ) (C : TypedDAG ι κ) (x : ι → ℂ) :
    (D.comp C).eval x = D.eval (C.eval x) := by
  funext j
  simp [eval, comp, LinearDAG.eval_comp, Function.comp_def]

@[simp] theorem eval_inputs (C : TypedDAG ι κ) (f : ι → τ) (x : τ → ℂ) :
    (C.inputs f).eval x = C.eval (x ∘ f) := by
  funext j
  simp [eval, inputs, LinearDAG.eval_withInputs, Function.comp_def]

@[simp] theorem eval_fanout (C : TypedDAG ι κ) (D : TypedDAG ι τ) (x : ι → ℂ) :
    (C.fanout D).eval x = Sum.elim (C.eval x) (D.eval x) := by
  funext j
  cases j <;> simp [eval, fanout, LinearDAG.eval_fanout, Function.comp_def]

@[simp] theorem size_matrix (A : Matrix κ ι ℂ) :
    (matrix A).size = 2 * Fintype.card κ * Fintype.card ι := LinearDAG.size_matrix _
@[simp] theorem eval_scale (c : κ → ℂ) (x : κ → ℂ) :
    (scale c).eval x = fun i => c i * x i := by
  funext i
  simp [eval, scale, LinearDAG.eval_layer, Gate.eval, Function.comp_def]

@[simp] theorem eval_addPair (x : κ ⊕ κ → ℂ) :
    (addPair (κ := κ)).eval x = fun i => x (Sum.inl i) + x (Sum.inr i) := by
  funext i
  simp [eval, addPair, LinearDAG.eval_layer, Gate.eval, Function.comp_def]

theorem size_stackFin (n : ℕ) (C : Fin n → TypedDAG ι κ) :
    (stackFin n C).size = ∑ i, (C i).size := by
  induction n with
  | zero => simp [stackFin]
  | succ n ih => simp [stackFin, ih, Fin.sum_univ_succ]

theorem eval_stackFin (n : ℕ) (C : Fin n → TypedDAG ι κ) (x : ι → ℂ) :
    (stackFin n C).eval x = fun j => (C j.1).eval x j.2 := by
  induction n with
  | zero => funext ⟨i,j⟩; exact Fin.elim0 i
  | succ n ih =>
    funext ⟨i,j⟩
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [stackFin, ih]

@[simp] theorem size_stack (C : τ → TypedDAG ι κ) :
    (stack C).size = ∑ i, (C i).size := by
  rw [stack, size_outputs, size_stackFin]
  exact (Fintype.equivFin τ).symm.sum_comp (fun i => (C i).size)
@[simp] theorem eval_stack (C : τ → TypedDAG ι κ) (x : ι → ℂ) :
    (stack C).eval x = fun j => (C j.1).eval x j.2 := by
  simp [stack, eval_stackFin, Function.comp_def]

@[simp] theorem size_parallel (C : TypedDAG ι κ) :
    (C.parallel τ).size = Fintype.card τ * C.size := by simp [parallel]
@[simp] theorem eval_parallel (C : TypedDAG ι κ) (x : τ × ι → ℂ) :
    (C.parallel τ).eval x = fun j => C.eval (fun i => x (j.1,i)) j.2 := by
  simp [parallel, Function.comp_def]

@[simp] theorem size_tensor (C : TypedDAG ι κ) (D : TypedDAG τ υ) :
    (C.tensor D).size = Fintype.card ι * D.size + Fintype.card υ * C.size := by
  simp [tensor]

theorem eval_tensor (C : TypedDAG ι κ) (D : TypedDAG τ υ)
    (A : Matrix κ ι ℂ) (B : Matrix υ τ ℂ)
    (hC : ∀ x, C.eval x = A.mulVec x) (hD : ∀ x, D.eval x = B.mulVec x)
    (x : ι × τ → ℂ) : (C.tensor D).eval x = (A ⊗ₖ B).mulVec x := by
  funext j
  simp only [tensor, eval_outputs, eval_comp, eval_inputs, eval_parallel, Function.comp_apply,
    Prod.swap, hC, hD, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

end TypedDAG
end ExactFourier

end

section
/-! Charged scalar DAGs for the tensor-axis local maps used in the cascade. -/
namespace ExactFourier
open scoped Kronecker
namespace TypedDAG
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

variable {α : Type} [Fintype α] [DecidableEq α]

theorem eval_tensorPower
    {α : Type} [Fintype α] [DecidableEq α] (A : Matrix α α ℂ) (k : ℕ) (x : TensorAxis.Space α k → ℂ) :
    (tensorPower A k).eval x = (TensorAxis.power A k).mulVec x := by
  induction k with
  | zero => simp [tensorPower,TensorAxis.power]
  | succ k ih =>
    exact eval_tensor _ _ _ _ ih (eval_matrix A) x

theorem size_tensorPower (A : Matrix α α ℂ) (k : ℕ) :
    (tensorPower A k).size = 2*Fintype.card α*k*Fintype.card α^k := by
  induction k with
  | zero => simp [tensorPower]
  | succ k ih =>
    rw [tensorPower,size_tensor,ih,size_matrix,TensorAxis.card_space,pow_succ]
    ring

end TypedDAG
end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.ClearedCircuit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/-! Radix-two algebra used by the scalar-convolution bound in the missing main
proof. This is the ordinary O(n log n) support algorithm, NOT a main saving. -/
namespace ExactFourier.RadixTwo
open scoped BigOperators
open Polynomial

theorem sum_even_odd {R : Type*} [AddCommMonoid R] (n : ℕ) (f : Fin (n+n) → R) :
    ∑ i, f i = (∑ i : Fin n, f (evenIndex n i)) + ∑ i : Fin n, f (oddIndex n i) := by
  rw [← Fintype.sum_equiv (parityEquiv n) (fun p => f (parityEquiv n p)) f (fun _ => rfl)]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  exact Finset.sum_add_distrib

theorem power_even (ω : ℂ) (r j : ℕ) : ω^(r*(2*j)) = (ω^2)^(r*j) := by
  rw [← pow_mul]
  congr 1
  ring

theorem power_odd (ω : ℂ) (r j : ℕ) : ω^(r*(2*j+1)) = ω^r * (ω^2)^(r*j) := by
  rw [← pow_mul, ← pow_add]
  congr 1
  ring

theorem evalAt_split (n : ℕ) (ω : ℂ) (x : Fin (n+n) → ℂ) (r : ℕ) :
    evalAt (n+n) ω x r = evalAt n (ω^2) (x ∘ evenIndex n) r +
      ω^r * evalAt n (ω^2) (x ∘ oddIndex n) r := by
  rw [evalAt, sum_even_odd]
  simp only [evenIndex, oddIndex, power_even, power_odd, Function.comp_apply, evalAt,
    Finset.mul_sum, mul_assoc]

theorem evalAt_periodic (n : ℕ) (ω : ℂ) (hω : ω^n=1) (x : Fin n → ℂ) (r : ℕ) :
    evalAt n ω x (r+n) = evalAt n ω x r := by
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.add_mul, pow_add, pow_mul ω n j.val, hω, one_pow, mul_one]

theorem square_period {n : ℕ} (ω : ℂ) (hω : ω^n = -1) : (ω^2)^n = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, hω]
  norm_num

/-- First and second frequency halves are the sum and difference butterfly. -/
theorem eval_split (n : ℕ) (ω : ℂ) (hω : ω^n = -1) (x : Fin (n+n) → ℂ) :
    eval (n+n) ω x = Fin.addCases
      (fun i => eval n (ω^2) (x ∘ evenIndex n) i + ω^i.val * eval n (ω^2) (x ∘ oddIndex n) i)
      (fun i => eval n (ω^2) (x ∘ evenIndex n) i - ω^i.val * eval n (ω^2) (x ∘ oddIndex n) i) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [eval, Fin.val_castAdd, Fin.addCases_left] using evalAt_split n ω x j.val
  · simp only [eval, Fin.val_natAdd, Fin.addCases_right]
    rw [Nat.add_comm n j.val, evalAt_split,
      evalAt_periodic n (ω^2) (square_period ω hω),
      evalAt_periodic n (ω^2) (square_period ω hω), pow_add, hω]
    ring

/-- Orthogonality of the exact n-th root evaluation matrix. -/
theorem orthogonality {n : ℕ} (hn : 0<n) (ω : ℂ) (hω : IsPrimitiveRoot ω n)
    (i k : Fin n) :
    (∑ j : Fin n, (ω⁻¹)^(i.val*j.val) * ω^(k.val*j.val)) =
      if i=k then (n : ℂ) else 0 := by
  have hn0 := Nat.ne_of_gt hn
  have hω0 := hω.ne_zero hn0
  have he : ∀ j : Fin n, (ω⁻¹)^(i.val*j.val) * ω^(k.val*j.val) =
      (ω^k.val / ω^i.val)^j.val := by
    intro j
    simp only [div_eq_mul_inv, mul_pow, inv_pow, pow_mul]
    rw [mul_comm]
  simp only [he]
  by_cases hik : i=k
  · subst k
    simp [hω0]
  · rw [ite_eq_right hik, Fin.sum_univ_eq_sum_range]
    have hne : ω^k.val / ω^i.val ≠ 1 := by
      intro h
      have hh : ω^k.val = ω^i.val := (div_eq_one_iff_eq (pow_ne_zero _ hω0)).mp h
      exact hik ((Fin.ext (hω.pow_inj k.isLt i.isLt hh)).symm)
    rw [geom_sum_eq hne]
    have hp : (ω^k.val / ω^i.val)^n = 1 := by
      rw [div_pow, ← pow_mul, Nat.mul_comm k.val n, pow_mul, hω.pow_eq_one,
        ← pow_mul, Nat.mul_comm i.val n, pow_mul, hω.pow_eq_one]
      simp
    rw [hp]
    simp

/-- The inverse FFT uses the inverse root and one scalar normalization. -/
theorem eval_inverse {n : ℕ} (hn : 0<n) (ω : ℂ) (hω : IsPrimitiveRoot ω n)
    (x : Fin n → ℂ) :
    eval n ω⁻¹ (eval n ω x) = fun i => (n : ℂ) * x i := by
  classical
  funext i
  simp only [eval, evalAt, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← Finset.sum_mul]
  have ho : ∀ k : Fin n,
      (∑ j : Fin n, (ω⁻¹)^(i.val*j.val) * ω^(j.val*k.val)) =
        if i=k then (n : ℂ) else 0 := by
    intro k
    simpa only [Nat.mul_comm k.val] using orthogonality hn ω hω i k
  simp only [ho]
  simp

/-- Polynomial evaluation of the vector of coefficients is exactly the DFT. -/
theorem eval_ofFn (n : ℕ) (ω : ℂ) (x : Fin n → ℂ) (i : Fin n) :
    (Polynomial.ofFn n x).eval (ω^i.val) = eval n ω x i := by
  classical
  rw [Polynomial.ofFn_eq_sum_monomial]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial, eval, evalAt, pow_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_comm]

/-- Transform, multiply by precomputed scalar evaluations, inverse transform.
The only degree condition is that the product is represented by fewer than n
coefficients, so there is no wraparound. -/
theorem convolution_formula {n : ℕ} (hn : 0<n) (ω : ℂ) (hω : IsPrimitiveRoot ω n)
    (f g : ℂ[X]) (hfg : (f*g).natDegree < n) :
    eval n ω⁻¹ (fun i => (n : ℂ)⁻¹ * f.eval (ω^i.val) * g.eval (ω^i.val)) =
      fun i => (f*g).coeff i.val := by
  classical
  let y : Fin n → ℂ := fun i => (f*g).coeff i.val
  have hy : Polynomial.ofFn n y = f*g := by
    ext j
    by_cases hj : j<n
    · simp [Polynomial.ofFn_coeff_eq_val_of_lt _ hj, y]
    · rw [Polynomial.ofFn_coeff_eq_zero_of_ge _ (by omega)]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hev : (fun i : Fin n => f.eval (ω^i.val) * g.eval (ω^i.val)) = eval n ω y := by
    funext i
    rw [← Polynomial.eval_mul, ← hy, eval_ofFn]
  have hscale : ∀ (z : Fin n → ℂ) (c : ℂ),
      eval n ω⁻¹ (fun i => c*z i) = fun i => c*eval n ω⁻¹ z i := by
    intro z c
    funext i
    simp only [eval, evalAt, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  simp_rw [mul_assoc (n : ℂ)⁻¹]
  have hev' (i : Fin n) : f.eval (ω^i.val) * g.eval (ω^i.val) = eval n ω y i :=
    congrFun hev i
  simp_rw [hev']
  rw [hscale, eval_inverse hn ω hω]
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  funext i
  simp [y, hnC]

end ExactFourier.RadixTwo

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.FFTCircuit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/-! The uniform scalar-convolution main dependency. All operations are charged;
truncated series and constants may vary with the requested length. -/
namespace ExactFourier.ScalarConvolution
open Polynomial CoefficientTime RadixTwo
open scoped BigOperators

/-- Inversion commutes exactly with truncated scalar multiplication. -/
theorem truncMatrix_inv (t : ℕ) (f : PowerSeries ℂ)
    (hf : PowerSeries.constantCoeff f ≠ 0) :
    (truncMatrix t f)⁻¹ = truncMatrix t f⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [← truncMatrix_mul, PowerSeries.mul_inv_cancel _ hf, truncMatrix_one]

end ExactFourier.ScalarConvolution

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.MonomialFeedback
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
noncomputable section
namespace ExactFourier.Embedded
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem complement_ne_pair (i j : α) (hij : i≠j) (a : complement (pair i j hij)) :
    a.val≠i ∧ a.val≠j := by
  constructor
  · intro h; exact a.property ⟨0,h.symm⟩
  · intro h; apply a.property; exact ⟨1,by simpa using h.symm⟩

theorem pair_matrix (i j : α) (hij : i≠j) (s t : ℂ) :
    matrix (pair i j hij) (!![1,s;t,1] : Matrix (Fin 2) (Fin 2) ℂ)=
      1+Matrix.single i j s+Matrix.single j i t := by
  ext a b
  obtain ⟨a,rfl⟩ := (coordinates (pair i j hij)).surjective a
  obtain ⟨b,rfl⟩ := (coordinates (pair i j hij)).surjective b
  have he (a b : Fin 2⊕complement (pair i j hij)) :
      matrix (pair i j hij) (!![1,s;t,1]) (coordinates (pair i j hij) a)
      (coordinates (pair i j hij) b)=
      Matrix.fromBlocks (!![1,s;t,1]) 0 0 (1 : Matrix (complement (pair i j hij)) (complement (pair i j hij)) ℂ) a b := by
    simp [matrix,Matrix.reindex_apply]
  rw [he]
  rcases a with a|a <;> rcases b with b|b
  · fin_cases a <;> fin_cases b <;> simp [Matrix.single,hij,Ne.symm hij]
  · have ha := complement_ne_pair i j hij b
    fin_cases a <;> simp [Matrix.single,Ne.symm ha.1,Ne.symm ha.2]
  · have ha := complement_ne_pair i j hij a
    fin_cases b <;> simp [Matrix.single,ha.1,ha.2,Ne.symm ha.1,Ne.symm ha.2]
  · have ha := complement_ne_pair i j hij a
    have hb := complement_ne_pair i j hij b
    simp [Matrix.single,Matrix.one_apply,Ne.symm ha.1,Ne.symm ha.2,Ne.symm hb.1,Ne.symm hb.2,Subtype.ext_iff]

end ExactFourier.Embedded

end
end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.MonomialTools
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier.MonomialMatrix
open scoped Kronecker
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem tensor
    {α : Type} {β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hA : MonomialMatrix A) (hB : MonomialMatrix B) : MonomialMatrix (A⊗ₖB) := by
  obtain ⟨σ,d,hd,ha⟩ := hA
  obtain ⟨τ,e,he,hb⟩ := hB
  refine ⟨σ.prodCongr τ,fun j => d j.1*e j.2,fun j => mul_ne_zero (hd _) (he _),?_⟩
  rintro ⟨i,k⟩ ⟨j,l⟩
  simp only [Matrix.kronecker_apply,ha,hb,Equiv.prodCongr_apply]
  split_ifs <;> simp_all

end ExactFourier.MonomialMatrix

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.MultiWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
noncomputable section
namespace ExactFourier.Embedded
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem card_complement
    {α : Type} {β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (e : β ↪ α) :
    Fintype.card β+Fintype.card (complement e)=Fintype.card α := by
  simpa using Fintype.card_congr (coordinates e)

/-- Complete a prescribed active-tuple matching with untouched spectator wires. -/
theorem exists_completion (e : β ↪ α) (f : β ↪ γ)
    (hcard : Fintype.card α≤Fintype.card γ) :
    ∃ g : α ↪ γ,e.trans g=f := by
  have hc : Fintype.card (complement e)≤Fintype.card (complement f) := by
    have he := card_complement e
    have hf := card_complement f
    omega
  obtain ⟨h⟩ := (Function.Embedding.nonempty_of_card_le hc)
  let s : (β⊕complement e) ↪ (β⊕complement f) := Function.Embedding.sumMap (Function.Embedding.refl _) h
  let g := (coordinates e).symm.toEmbedding.trans (s.trans (coordinates f).toEmbedding)
  refine ⟨g,?_⟩
  ext i
  change coordinates f (s ((coordinates e).symm (e i)))=f i
  rw [← coordinates_inl e i,Equiv.symm_apply_apply]
  rfl

variable {π : Type} [Fintype π] [DecidableEq π]
 {δ ε : π→Type} [∀ p,Fintype (δ p)] [∀ p,Fintype (ε p)]
 [∀ p,DecidableEq (δ p)] [∀ p,DecidableEq (ε p)]

theorem matrix_sigmaEmbed (e : ∀ p,δ p ↪ ε p) (A : ∀ p,Matrix (δ p) (δ p) ℂ) :
    matrix (sigmaEmbed e) (Matrix.blockDiagonal' A)=
      Matrix.blockDiagonal' (fun p=>matrix (e p) (A p)) := by
  classical
  ext ⟨p,a⟩ ⟨q,b⟩
  by_cases hpq : p=q
  · subst q
    rw [Matrix.blockDiagonal'_apply_eq]
    by_cases ha : a∈Set.range (e p)
    · obtain ⟨a,rfl⟩ := ha
      by_cases hb : b∈Set.range (e p)
      · obtain ⟨b,rfl⟩ := hb
        change matrix (sigmaEmbed e) (Matrix.blockDiagonal' A)
          (sigmaEmbed e ⟨p,a⟩) (sigmaEmbed e ⟨p,b⟩)=_
        rw [matrix_on,Matrix.blockDiagonal'_apply_eq,matrix_on]
      · rw [matrix_off_col (e p) _ _ _ hb,matrix_off_col]
        · simp
        · rintro ⟨⟨q,b'⟩,h⟩
          have hq := congrArg Sigma.fst h
          change q=p at hq
          subst q
          exact hb ⟨b',eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
    · rw [matrix_off_row (e p) _ _ _ ha,matrix_off_row]
      · simp
      · rintro ⟨⟨q,a'⟩,h⟩
        have hq := congrArg Sigma.fst h
        change q=p at hq
        subst q
        exact ha ⟨a',eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hpq]
    by_cases ha : (⟨p,a⟩ : Σ p,ε p)∈Set.range (sigmaEmbed e)
    · obtain ⟨i,hi⟩ := ha
      by_cases hb : (⟨q,b⟩ : Σ p,ε p)∈Set.range (sigmaEmbed e)
      · obtain ⟨j,hj⟩ := hb
        rw [← hi,← hj,matrix_on]
        apply Matrix.blockDiagonal'_apply_ne
        have hi' := congrArg Sigma.fst hi
        have hj' := congrArg Sigma.fst hj
        change i.1=p at hi'
        change j.1=q at hj'
        simpa [hi',hj'] using hpq
      · rw [matrix_off_col _ _ _ _ hb]
        simp [hpq]
    · rw [matrix_off_row _ _ _ _ ha]
      simp [hpq]

end ExactFourier.Embedded

end
end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.WordScheduling
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier
variable {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
 [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

theorem reindex_comp
    {α : Type} {β : Type} {γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ] (e : α≃β) (f : β≃γ) (M : Matrix α α ℂ) :
 Matrix.reindex f f (Matrix.reindex e e M)=Matrix.reindex (e.trans f) (e.trans f) M := rfl

end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.PiTensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
noncomputable section
namespace ExactFourier.PiTensor
variable {ι : Type} [Fintype ι] [DecidableEq ι]
 {D : ι→Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]

theorem mul
    {ι : Type} [Fintype ι] [DecidableEq ι] {D : ι → Type} [(i : ι) → Fintype (D i)] [(i : ι) → DecidableEq (D i)] (A B : ∀ i,Matrix (D i) (D i) ℂ) : matrix (A*B)=matrix A*matrix B := by
 classical
 ext x y
 simp only [matrix,Pi.mul_apply,Matrix.mul_apply]
 simp_rw [← Finset.prod_mul_distrib]
 exact Fintype.prod_sum fun i j=>A i (x i) j*B i j (y i)

end ExactFourier.PiTensor

end
end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.LiveSectors
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
noncomputable section
namespace ExactFourier.Packing
variable {α : Type} [Fintype α] [DecidableEq α]

theorem embeddedCall_eq {q w : ℕ} (A : Matrix (Fin q) (Fin q) ℂ) (e : Fin q↪Fin w) :
 embeddedCall A e=Embedded.matrix e A := by
 classical
 ext i j
 by_cases hi : ∃ a,e a=i
 · obtain ⟨a,rfl⟩ := hi
   by_cases hj : ∃ b,e b=j
   · obtain ⟨b,rfl⟩ := hj
     simp [embeddedCall,e.injective.eq_iff,Embedded.matrix_on]
   · rw [Embedded.matrix_off_col e A _ _ (by simpa [Set.mem_range] using hj)]
     have hij : e a≠j := fun h=>hj ⟨a,h⟩
     simp [embeddedCall,e.injective.eq_iff,hij]
     exact Finset.sum_eq_zero (fun b _=>by simp [show e b≠j from fun h=>hj ⟨b,h⟩])
 · rw [Embedded.matrix_off_row e A _ _ (by simpa [Set.mem_range] using hi)]
   have hz : (∑ a : Fin q,∑ b : Fin q,if e a=i then (if e b=j then A a b else 0) else 0)=0 := by
    apply Finset.sum_eq_zero
    intro a _
    simp [show e a≠i from fun h=>hi ⟨a,h⟩]
   simp only [embeddedCall,hz,hi,not_false_eq_true,and_true,zero_add]

end ExactFourier.Packing

end
end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.GraphBlocks
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
noncomputable section
namespace ExactFourier

namespace Layered
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
theorem unit {M : Matrix α α ℂ} {d : ℕ} (h : Layered M d) : IsUnit M := by
 induction h with
 | identity => exact isUnit_one
 | mono M hM => exact hM.unit M
 | pair M hM => exact hM
 | mul hM hN ihM ihN => exact ihM.mul ihN
 | reindex f hM ih => exact TensorTools.unit_reindex _ _ ih
 | sum hM hN ihM ihN => exact Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨ihM,ihN⟩
 | weaken h hde ih => exact ih

theorem parallel {M : Matrix α α ℂ} {N : Matrix β β ℂ} {d e : ℕ}
 (hM : Layered M d) (hN : Layered N e) :
 Layered (Matrix.fromBlocks M 0 0 N) (max d e) :=
 (hM.weaken (le_max_left _ _)).sum (hN.weaken (le_max_right _ _))

 theorem embed (e : α↪β) {M : Matrix α α ℂ} {d : ℕ} (h : Layered M d) :
 Layered (Embedded.matrix e M) d :=
 (h.sum (Layered.identity.weaken (Nat.zero_le d))).reindex (Embedded.coordinates e)
end Layered
end ExactFourier

end
end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.CircuitCost
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
noncomputable section
open scoped Kronecker
namespace ExactFourier
namespace CircuitCost
variable {α β : Type} [Fintype α] [Fintype β]

theorem optimal (M : Matrix β α ℂ) : ∃ C : TypedDAG α β,C.size=cost M ∧ Realizes C M := by
 classical
 exact Nat.find_spec (exists_size M)

theorem cost_le (M : Matrix β α ℂ) (C : TypedDAG α β) (hC : Realizes C M) : cost M≤C.size := by
 classical
 exact Nat.find_min' (exists_size M) ⟨C,rfl,hC⟩

variable [DecidableEq α] [DecidableEq β]
@[simp] theorem cost_one : cost (1 : Matrix α α ℂ)=0 := by
 apply Nat.eq_zero_of_le_zero
 have hh := cost_le (1 : Matrix α α ℂ) TypedDAG.identity (by intro x; simp)
 exact hh

theorem cost_mul
    {α : Type} [Fintype α] [DecidableEq α] (M N : Matrix α α ℂ) : cost (M*N)≤cost M+cost N := by
 obtain ⟨C,hC,hc⟩ := optimal M
 obtain ⟨D,hD,hd⟩ := optimal N
 have hh := cost_le (M*N) (C.comp D) (by
  intro x; rw [TypedDAG.eval_comp,hc,hd,Matrix.mulVec_mulVec])
 simpa [hC,hD,Nat.add_comm] using hh

theorem cost_reindex_le
    {α : Type} {β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (e : α≃β) (M : Matrix α α ℂ) :
 cost (Matrix.reindex e e M)≤cost M := by
 obtain ⟨C,hC,hc⟩ := optimal M
 have hh := cost_le (Matrix.reindex e e M) ((C.inputs e).outputs e.symm) (by
  intro x
  ext j
  simp only [TypedDAG.eval_outputs,TypedDAG.eval_inputs,hc,Function.comp_apply,Matrix.mulVec,dotProduct,
   Matrix.reindex_apply,Matrix.submatrix_apply]
  simpa only [Equiv.symm_apply_apply] using e.sum_comp (fun i=>M (e.symm j) (e.symm i)*x i))
 simpa [hC] using hh

theorem cost_reindex (e : α≃β) (M : Matrix α α ℂ) : cost (Matrix.reindex e e M)=cost M := by
 apply le_antisymm (cost_reindex_le e M)
 have hh := cost_reindex_le e.symm (Matrix.reindex e e M)
 have he : Matrix.reindex e.symm e.symm (Matrix.reindex e e M)=M := by ext i j; simp [Matrix.reindex_apply]
 rw [he] at hh
 exact hh

theorem cost_monomial (M : Matrix α α ℂ) (hM : MonomialMatrix M) : cost M≤Fintype.card α := by
 obtain ⟨s,d,hd,hs⟩ := hM
 have hh := cost_le M ((TypedDAG.scale d).outputs s.symm) (by
  intro x
  ext i
  simp only [TypedDAG.eval_outputs,TypedDAG.eval_scale,Function.comp_apply,Matrix.mulVec,dotProduct]
  symm
  rw [Finset.sum_eq_single (s.symm i)]
  · simp [hs]
  · intro j hj hji
    have h : i≠s j := by intro he; exact hji (by rw [he,s.symm_apply_apply])
    simp [hs,h]
  · simp)
 simpa using hh

theorem cost_sum
    {α : Type} {β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (M : Matrix α α ℂ) (N : Matrix β β ℂ) :
 cost (Matrix.fromBlocks M 0 0 N)≤cost M+cost N := by
 obtain ⟨C,hC,hc⟩ := optimal M
 obtain ⟨D,hD,hd⟩ := optimal N
 have hh := cost_le (Matrix.fromBlocks M 0 0 N) ((C.inputs Sum.inl).fanout (D.inputs Sum.inr)) (by
  intro x
  ext i
  cases i <;> simp [TypedDAG.eval_fanout,TypedDAG.eval_inputs,hc,hd,Matrix.mulVec,dotProduct,Fintype.sum_sum_type])
 simpa [hC,hD] using hh

theorem cost_tensor
    {α : Type} {β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (M : Matrix α α ℂ) (N : Matrix β β ℂ) :
 cost (M⊗ₖN)≤Fintype.card β*cost M+Fintype.card α*cost N := by
 obtain ⟨C,hC,hc⟩ := optimal M
 obtain ⟨D,hD,hd⟩ := optimal N
 have hh := cost_le (M⊗ₖN) (C.tensor D) (TypedDAG.eval_tensor C D M N hc hd)
 simpa [hC,hD,Nat.add_comm] using hh
end CircuitCost
end ExactFourier

end
end

section
noncomputable section
namespace ExactFourier.Layered

theorem blocks_fin (n : ℕ) (D : Fin n→Type) [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
 (M : ∀ i,Matrix (D i) (D i) ℂ) (d : ℕ) (hM : ∀ i,Layered (M i) d) :
 Layered (Matrix.blockDiagonal' M) d := by
 induction n with
 | zero =>
  have he : Matrix.blockDiagonal' M=(1 : Matrix (Σ i,D i) (Σ i,D i) ℂ) := by
   ext ⟨i,x⟩; exact Fin.elim0 i
  rw [he]
  exact identity.weaken (Nat.zero_le d)
 | succ n ih =>
  have h := (hM 0).sum (ih (fun i=>D i.succ) (fun i=>M i.succ) (fun i=>hM i.succ))
  have he : Matrix.reindex (sigmaFinSucc D).symm (sigmaFinSucc D).symm
   (Matrix.fromBlocks (M 0) 0 0 (Matrix.blockDiagonal' (fun i : Fin n=>M i.succ)))=
   Matrix.blockDiagonal' M := by
   ext ⟨i,x⟩ ⟨j,y⟩
   refine Fin.cases ?_ (fun i=>?_) i x <;> intro x <;>
    refine Fin.cases ?_ (fun j=>?_) j y <;> intro y <;>
    simp [Matrix.reindex_apply,sigmaFinSucc,Matrix.blockDiagonal'_apply,Fin.succ_ne_zero,eq_comm]
  rw [← he]
  exact h.reindex _

theorem blocks {σ : Type} [Fintype σ] [DecidableEq σ]
 (D : σ→Type) [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
 (M : ∀ i,Matrix (D i) (D i) ℂ) (d : ℕ) (hM : ∀ i,Layered (M i) d) :
 Layered (Matrix.blockDiagonal' M) d := by
 let e := (Fintype.equivFin σ).symm
 let f : (Σ i : Fin (Fintype.card σ),D (e i))≃(Σ i,D i) := Equiv.sigmaCongrLeft e
 have h := blocks_fin (Fintype.card σ) (fun i=>D (e i)) (fun i=>M (e i)) d (fun i=>hM (e i))
 have he : Matrix.reindex f f (Matrix.blockDiagonal' (fun i=>M (e i)))=Matrix.blockDiagonal' M := by
  ext x y
  obtain ⟨⟨i,x⟩,rfl⟩ := f.surjective x
  obtain ⟨⟨j,y⟩,rfl⟩ := f.surjective y
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  change Matrix.blockDiagonal' (fun i=>M (e i)) ⟨i,x⟩ ⟨j,y⟩ =
   Matrix.blockDiagonal' M ⟨e i,x⟩ ⟨e j,y⟩
  by_cases hij : i=j
  · subst j; simp [Matrix.blockDiagonal'_apply]
  · simp [Matrix.blockDiagonal'_apply,hij,e.injective.ne hij]
 rw [← he]
 exact h.reindex f

theorem blockDiagonal {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]
 (M : σ→Matrix α α ℂ) (d : ℕ) (hM : ∀ i,Layered (M i) d) :
 Layered (Matrix.blockDiagonal M) d := by
 let e : (Σ _ : σ,α)≃(α×σ) := (Equiv.sigmaEquivProd σ α).trans (Equiv.prodComm σ α)
 have he : Matrix.reindex e e (Matrix.blockDiagonal' M)=Matrix.blockDiagonal M := by
  ext ⟨x,i⟩ ⟨y,j⟩
  simp [e,Matrix.reindex_apply,Matrix.blockDiagonal'_apply,Matrix.blockDiagonal]
 rw [← he]
 exact (blocks (fun _=>α) M d hM).reindex e

end ExactFourier.Layered

end
end

section
noncomputable section
namespace ExactFourier.Layered
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem two_reindex {M : Matrix α α ℂ} {d : ℕ} (h : Layered M d) (e f : α≃β) :
 Layered (Matrix.reindex e f M) (d+1) := by
 have hh := (h.reindex e).mul (Layered.mono (permM (f.symm.trans e))
   (permM_monomial _))
 have he : Matrix.reindex e e M * permM (f.symm.trans e)=Matrix.reindex e f M := by
  ext i j
  simp [mul_permM_apply,Matrix.reindex_apply]
 rw [he] at hh
 exact hh
end ExactFourier.Layered

end
end

section
noncomputable section
namespace ExactFourier

namespace Round
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
theorem one : Round (1 : Matrix α α ℂ) := mono _ MonomialMatrix.one

theorem joint_length
    {α : Type} {β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (M : List (Matrix α α ℂ)) (N : List (Matrix β β ℂ)) (h : M.length=N.length) :
 (joint M N).length=M.length := by simp [joint,h]

theorem joint_prod (M : List (Matrix α α ℂ)) (N : List (Matrix β β ℂ)) (h : M.length=N.length) :
 (joint M N).prod=Matrix.fromBlocks M.prod 0 0 N.prod := by
 induction M generalizing N with
 | nil =>
  have hn : N=[] := List.length_eq_zero_iff.mp h.symm
  subst N
  simp [joint,Matrix.fromBlocks_one]
 | cons a M ih =>
  cases N with
  | nil => simp at h
  | cons b N =>
   simp only [joint,List.zipWith_cons_cons,List.prod_cons]
   rw [show (List.zipWith (fun X Y=>Matrix.fromBlocks X 0 0 Y) M N).prod=
    Matrix.fromBlocks M.prod 0 0 N.prod from ih N (by simpa using h)]
   simp [Matrix.fromBlocks_multiply]

theorem joint_all
    {α : Type} {β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (M : List (Matrix α α ℂ)) (N : List (Matrix β β ℂ))
 (P : Matrix α α ℂ → Prop) (Q : Matrix β β ℂ → Prop)
 (R : Matrix (α⊕β) (α⊕β) ℂ → Prop)
 (hM : ∀ X∈M,P X) (hN : ∀ X∈N,Q X)
 (hR : ∀ X Y,P X → Q Y → R (Matrix.fromBlocks X 0 0 Y)) : ∀ X∈joint M N,R X := by
 induction M generalizing N with
 | nil => simp [joint]
 | cons a M ih =>
  cases N with
  | nil => simp [joint]
  | cons b N =>
   simp only [joint,List.zipWith_cons_cons,List.mem_cons]
   intro X hX
   rcases hX with rfl|hX
   · exact hR a b (hM a (by simp)) (hN b (by simp))
   · exact ih N (fun X hX=>hM X (by simp [hX]))
       (fun X hX=>hN X (by simp [hX])) X hX

theorem joint_rounds (M : List (Matrix α α ℂ)) (N : List (Matrix β β ℂ))
 (hM : ∀ X∈M,Round X) (hN : ∀ X∈N,Round X) : ∀ X∈joint M N,Round X :=
 joint_all M N Round Round Round hM hN (fun _ _ h h' => h.sum h')
end Round

namespace Layered
variable {α : Type} [Fintype α] [DecidableEq α]
/-- Finite lists of simultaneous rounds, with identity padding and no change of width. -/
theorem rounds {M : Matrix α α ℂ} {d : ℕ} (h : Layered M d) :
 ∃ L : List (Matrix α α ℂ),L.length=d ∧ L.prod=M ∧ ∀ X∈L,Round X := by
 induction h with
 | identity => exact ⟨[],rfl,rfl,by simp⟩
 | mono M hM => exact ⟨[M],rfl,by simp,by simpa using Round.mono M hM⟩
 | pair M hM => exact ⟨[M],rfl,by simp,by simpa using Round.pair M hM⟩
 | mul hM hN ihM ihN =>
  obtain ⟨L,hL,hp,hr⟩ := ihM
  obtain ⟨K,hK,hq,hs⟩ := ihN
  refine ⟨L++K,by simp [hL,hK],by simp [hp,hq],?_⟩
  intro X hX
  rcases List.mem_append.mp hX with hX|hX
  · exact hr X hX
  · exact hs X hX
 | reindex e hM ih =>
  obtain ⟨L,hL,hp,hr⟩ := ih
  refine ⟨L.map (Matrix.reindex e e),by simp [hL],?_,?_⟩
  · rw [← hp]
    exact (Matrix.reindexAlgEquiv ℂ ℂ e).toMonoidHom.map_list_prod L |>.symm
  · intro X hX
    obtain ⟨Y,hY,rfl⟩ := List.mem_map.mp hX
    exact (hr Y hY).reindex e
 | sum hM hN ihM ihN =>
  obtain ⟨L,hL,hp,hr⟩ := ihM
  obtain ⟨K,hK,hq,hs⟩ := ihN
  refine ⟨Round.joint L K,(Round.joint_length L K (hL.trans hK.symm)).trans hL,?_,Round.joint_rounds L K hr hs⟩
  rw [Round.joint_prod L K (hL.trans hK.symm),hp,hq]
 | @weaken _ _ _ _ d e h hde ih =>
  obtain ⟨L,hL,hp,hr⟩ := ih
  refine ⟨L++List.replicate (e-d) 1,by simp [hL]; omega,by simp [hp],?_⟩
  intro X hX
  rcases List.mem_append.mp hX with hX|hX
  · exact hr X hX
  · have hx : X=1 := (List.mem_replicate.mp hX).2
    rw [hx]; exact Round.one
end Layered
end ExactFourier

end
end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.TensorCostAlgebra
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
noncomputable section
open scoped Kronecker
namespace ExactFourier
namespace CircuitCost
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
 [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem tensor_comm (M : Matrix α α ℂ) (N : Matrix β β ℂ) : cost (M⊗ₖN)=cost (N⊗ₖM) := by
 have he : Matrix.reindex (Equiv.prodComm α β) (Equiv.prodComm α β) (M⊗ₖN)=N⊗ₖM := by
  ext i j; exact mul_comm _ _
 rw [← he,cost_reindex]

theorem tensor_assoc (M : Matrix α α ℂ) (N : Matrix β β ℂ) (P : Matrix γ γ ℂ) :
 cost ((M⊗ₖN)⊗ₖP)=cost (M⊗ₖ(N⊗ₖP)) := by
 have he : Matrix.reindex (Equiv.prodAssoc α β γ) (Equiv.prodAssoc α β γ) ((M⊗ₖN)⊗ₖP)=M⊗ₖ(N⊗ₖP) := by
  ext i j; exact mul_assoc _ _ _
 rw [← he,cost_reindex]

theorem tensor_sum (M : Matrix α α ℂ) (N : Matrix β β ℂ) (P : Matrix γ γ ℂ) :
 cost (Matrix.fromBlocks M 0 0 N⊗ₖP)≤cost (M⊗ₖP)+cost (N⊗ₖP) := by
 have he : Matrix.reindex (Equiv.sumProdDistrib α β γ) (Equiv.sumProdDistrib α β γ)
   (Matrix.fromBlocks M 0 0 N⊗ₖP)=Matrix.fromBlocks (M⊗ₖP) 0 0 (N⊗ₖP) := by
  ext i j; cases i <;> cases j <;> simp [Matrix.reindex_apply,Equiv.sumProdDistrib]
 rw [← cost_reindex (Equiv.sumProdDistrib α β γ),he]
 exact cost_sum _ _

theorem tensor_one_le (M : Matrix α α ℂ) : cost (M⊗ₖ(1 : Matrix β β ℂ))≤Fintype.card β*cost M := by
 simpa using cost_tensor M (1 : Matrix β β ℂ)

theorem tensor_punit (M : Matrix α α ℂ) : cost (M⊗ₖ(1 : Matrix PUnit PUnit ℂ))=cost M := by
 have he : Matrix.reindex (Equiv.prodPUnit α) (Equiv.prodPUnit α) (M⊗ₖ(1 : Matrix PUnit PUnit ℂ))=M := by
  ext i j; simp [Matrix.reindex_apply]
 exact (cost_reindex (Equiv.prodPUnit α) _).symm.trans (congrArg cost he)

theorem tensor_exchange (M : Matrix α α ℂ) (N : Matrix β β ℂ) (P : Matrix γ γ ℂ) :
 cost ((M⊗ₖN)⊗ₖP)=cost ((M⊗ₖP)⊗ₖN) := by
 let e : ((α×β)×γ)≃((α×γ)×β) :=
  ((Equiv.prodAssoc α β γ).trans ((Equiv.refl α).prodCongr (Equiv.prodComm β γ))).trans (Equiv.prodAssoc α γ β).symm
 have he : Matrix.reindex e e ((M⊗ₖN)⊗ₖP)=(M⊗ₖP)⊗ₖN := by
  ext i j
  change (M i.1.1 j.1.1*N i.2 j.2)*P i.1.2 j.1.2=(M i.1.1 j.1.1*P i.1.2 j.1.2)*N i.2 j.2
  ring
 exact (cost_reindex e _).symm.trans (congrArg cost he)

end CircuitCost

namespace TensorAxis
variable {α : Type} [Fintype α] [DecidableEq α]

theorem power_entries
    {α : Type} [Fintype α] [DecidableEq α] (M : Matrix α α ℂ) (k : ℕ) (x y : Space α k) :
 power M k x y=∏ i : Fin k,M (funCoordinates (α := α) k x i) (funCoordinates (α := α) k y i) := by
 induction k with
 | zero => simp [power,funCoordinates]
 | succ k ih =>
  change power M k x.1 y.1*M x.2 y.2=_
  rw [Fin.prod_univ_castSucc,ih]
  simp [funCoordinates]

theorem power_fun_reindex (M : Matrix α α ℂ) (k : ℕ) :
 Matrix.reindex (funCoordinates (α := α) k) (funCoordinates (α := α) k) (power M k)=
  fun x y=>∏i,M (x i) (y i) := by
 ext x y
 simp [Matrix.reindex_apply,power_entries]

theorem power_append
    {α : Type} [Fintype α] [DecidableEq α] (M : Matrix α α ℂ) (k l : ℕ) :
 Matrix.reindex (appendCoordinates (α := α) k l) (appendCoordinates (α := α) k l) (power M (k+l))=
 power M k⊗ₖpower M l := by
 induction l with
 | zero => ext i j; simp [appendCoordinates,power,Matrix.reindex_apply]
 | succ l ih =>
  ext i j
  change power M (k+l) ((appendCoordinates (α := α) k l).symm (i.1,i.2.1))
   ((appendCoordinates (α := α) k l).symm (j.1,j.2.1))*M i.2.2 j.2.2=_
  have h := congrFun (congrFun ih (i.1,i.2.1)) (j.1,j.2.1)
  dsimp [Matrix.reindex_apply] at h
  rw [h]
  exact mul_assoc _ _ _

theorem power_reindex {β : Type} [Fintype β] [DecidableEq β] (e : α≃β) (M : Matrix α α ℂ) (k : ℕ) :
 ∃ f : Space α k≃Space β k,Matrix.reindex f f (power M k)=power (Matrix.reindex e e M) k := by
 induction k with
 | zero => exact ⟨Equiv.refl _,rfl⟩
 | succ k ih =>
  obtain ⟨f,hf⟩ := ih
  refine ⟨f.prodCongr e,?_⟩
  change Matrix.reindex (f.prodCongr e) (f.prodCongr e) (Matrix.kronecker (power M k) M)=_
  rw [ExactFourier.reindex_tensor,hf]
  rfl
end TensorAxis
end ExactFourier

end
end

section
noncomputable section
namespace ExactFourier.Amplification

theorem avg_mono {p : ℝ} (hp : 0≤p) (hp1 : p≤1) (f g : ℕ→ℝ) (j r : ℕ)
 (h : ∀ i, r ≤ i → i ≤ r+j → f i ≤ g i) : avg p f j r≤avg p g j r := by
 induction j generalizing r with
 | zero => exact h r le_rfl (by omega)
 | succ j ih =>
  dsimp only [avg]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hp
    apply ih (r+1)
    intro i hi hj; exact h i (by omega) (by omega)
  · apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply ih r
    intro i hi hj; exact h i hi (by omega)

theorem avg_const_mul (p C : ℝ) (f : ℕ→ℝ) (j r : ℕ) :
 avg p (fun i=>C*f i) j r=C*avg p f j r := by
 induction j generalizing r with
 | zero => rfl
 | succ j ih => simp only [avg,ih]; ring

theorem avg_rpow {p a : ℝ} (hp : 0≤p) (hp1 : p≤1) (ha : 0≤a) (ha1 : a≤1) (j r : ℕ) :
 avg p (fun i=>(i+1 : ℝ)^a) j r≤((r : ℝ)+p*j+1)^a := by
 induction j generalizing r with
 | zero => simp [avg]
 | succ j ih =>
  have hc := (Real.concaveOn_rpow ha ha1).2
   (show (r+1 : ℝ)+p*j+1∈Set.Ici (0:ℝ) from (show (0:ℝ) ≤ (r+1 : ℝ)+p*j+1 by positivity))
   (show (r : ℝ)+p*j+1∈Set.Ici (0:ℝ) from (show (0:ℝ) ≤ (r : ℝ)+p*j+1 by positivity))
   hp (show 0≤1-p by linarith) (by ring : p+(1-p)=1)
  simp only [smul_eq_mul] at hc
  have he : p*((r+1 : ℝ)+p*j+1)+(1-p)*((r : ℝ)+p*j+1)=(r : ℝ)+p*(j+1)+1 := by ring
  rw [he] at hc
  dsimp only [avg]
  have h1 := mul_le_mul_of_nonneg_left (ih (r+1)) hp
  have h2 := mul_le_mul_of_nonneg_left (ih r) (show 0≤1-p by linarith)
  push_cast at h1 ⊢
  exact (add_le_add h1 h2).trans hc
end ExactFourier.Amplification

end
end

section
noncomputable section
open scoped Kronecker
namespace ExactFourier.Amplification
open CircuitCost TensorAxis

variable {α δ : Type} [Fintype α] [Fintype δ] [DecidableEq α] [DecidableEq δ]

theorem cost_sectors (A : Matrix α α ℂ) (j r : ℕ) :
 cost (power (Matrix.fromBlocks A 0 0 (1 : Matrix δ δ ℂ)) j⊗ₖpower A r)≤
 sectorCost (fun k=>cost (power A k)) (Fintype.card δ) j r := by
 induction j generalizing r with
 | zero =>
  change cost ((1 : Matrix PUnit PUnit ℂ)⊗ₖpower A r)≤_
  rw [tensor_comm,tensor_punit]
  rfl
 | succ j ih =>
  let B := Matrix.fromBlocks A 0 0 (1 : Matrix δ δ ℂ)
  change cost ((power B j⊗ₖB)⊗ₖpower A r)≤_
  rw [tensor_exchange,tensor_comm]
  have h := tensor_sum A (1 : Matrix δ δ ℂ) (power B j⊗ₖpower A r)
  rw [tensor_comm A _,tensor_assoc,tensor_comm (1 : Matrix δ δ ℂ) _] at h
  have h1 := ih (r+1)
  have h2 := (tensor_one_le (β := δ) (power B j⊗ₖpower A r)).trans
    (Nat.mul_le_mul_left (Fintype.card δ) (ih r))
  exact h.trans (Nat.add_le_add h1 h2)

theorem cost_call_power (A : Matrix α α ℂ) (e : α ↪ δ) (j : ℕ) :
 cost (power (Embedded.matrix e A) j)≤
 sectorCost (fun k=>cost (power A k)) (Fintype.card (Embedded.complement e)) j 0 := by
 obtain ⟨f,hf⟩ := power_reindex (Embedded.coordinates e)
   (Matrix.fromBlocks A 0 0 (1 : Matrix (Embedded.complement e) (Embedded.complement e) ℂ)) j
 have h := cost_sectors (δ := Embedded.complement e) A j 0
 rw [power,tensor_punit] at h
 change cost (power (Matrix.reindex (Embedded.coordinates e) (Embedded.coordinates e) _) j) ≤ _
 rw [← hf,cost_reindex]
 exact h

theorem sectorCost_avg (l : ℕ→ℕ) {q s : ℕ} (hq : 0<q) (j r : ℕ) :
 (sectorCost l s j r : ℝ)=(q : ℝ)^r*(q+s : ℝ)^j *
 avg ((q : ℝ)/(q+s)) (fun i=>(l i : ℝ)/(q : ℝ)^i) j r := by
 have hq' : (q : ℝ)≠0 := by positivity
 have hQ : (q+s : ℝ)≠0 := by positivity
 induction j generalizing r with
 | zero => simp only [sectorCost,avg,pow_zero,mul_one]; field_simp
 | succ j ih =>
  simp only [sectorCost,Nat.cast_add,Nat.cast_mul,ih,avg,pow_succ]
  field_simp
  ring
end ExactFourier.Amplification

end
end

section
noncomputable section
open scoped Kronecker
namespace ExactFourier
namespace TensorAxis
variable {α : Type} [Fintype α] [DecidableEq α]
theorem power_group (A : Matrix α α ℂ) (b j : ℕ) :
 ∃ e : Space α (b*j)≃Space (Space α b) j,
 Matrix.reindex e e (power A (b*j))=power (power A b) j := by
 induction j with
 | zero => exact ⟨Equiv.refl _,rfl⟩
 | succ j ih =>
  obtain ⟨e,he⟩ := ih
  rw [Nat.mul_succ]
  refine ⟨(appendCoordinates (α := α) (b*j) b).trans (e.prodCongr (Equiv.refl _)),?_⟩
  rw [← reindex_comp,power_append]
  change Matrix.reindex (e.prodCongr (Equiv.refl _)) (e.prodCongr (Equiv.refl _))
   (Matrix.kronecker (power A (b*j)) (power A b))=_
  rw [reindex_tensor,he]
  rfl

theorem power_monomial (A : Matrix α α ℂ) (hA : MonomialMatrix A) (j : ℕ) :
 MonomialMatrix (power A j) := by
 induction j with
 | zero => exact MonomialMatrix.one
 | succ j ih => exact ih.tensor hA

theorem source_power_reindex {q : ℕ} (A : Matrix (Fin q) (Fin q) ℂ) (b : ℕ) :
 Matrix.reindex ((funCoordinates (α := Fin q) b).trans (tensorCoordinates q b).symm)
  ((funCoordinates (α := Fin q) b).trans (tensorCoordinates q b).symm) (power A b)=tensorPower A b := by
 rw [← reindex_comp,power_fun_reindex]
 ext i j
 rfl
end TensorAxis

namespace Amplification
open CircuitCost TensorAxis

theorem cost_group {α : Type} [Fintype α] [DecidableEq α] (A : Matrix α α ℂ) (b j : ℕ) :
 cost (power A (b*j))=cost (power (power A b) j) := by
 obtain ⟨e,he⟩ := power_group A b j
 rw [← he,cost_reindex]

theorem cost_reindexed_power {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
 (e : α≃β) (A : Matrix α α ℂ) (j : ℕ) :
 cost (power (Matrix.reindex e e A) j)=cost (power A j) := by
 obtain ⟨f,hf⟩ := power_reindex e A j
 rw [← hf,cost_reindex]

theorem complement_card {q Q : ℕ} (e : Fin q↪Fin Q) : Fintype.card (Embedded.complement e)=Q-q := by
 have hh := Fintype.card_congr (Embedded.coordinates e)
 simp only [Fintype.card_sum,Fintype.card_fin] at hh
 omega

theorem cost_word_power {q Q : ℕ} (A : Matrix (Fin q) (Fin q) ℂ)
 (W : List (WordStep A Q)) (j : ℕ) :
 cost (power (wordMatrix W) j)≤W.length*Q^j+
 wordCalls W*sectorCost (fun k=>cost (power A k)) (Q-q) j 0 := by
 induction W with
 | nil => simp [wordMatrix,wordCalls]
 | cons s W ih =>
  have he : wordMatrix (s::W)=wordMatrix W*s.matrix := by
   simp [wordMatrix,List.prod_append]
  rw [he,← mul_power]
  have h := cost_mul (power (wordMatrix W) j) (power s.matrix j)
  apply h.trans
  cases s with
  | monomial M hM =>
   have hm := cost_monomial (power M j) (power_monomial M hM j)
   simp only [card_space,Fintype.card_fin] at hm
   simp only [WordStep.matrix] at h ⊢
   simp only [List.length_cons,wordCalls,List.map_cons,List.sum_cons,WordStep.calls,zero_add]
   change _≤(W.length+1)*Q^j+wordCalls W*sectorCost _ _ _ _
   nlinarith
  | call e =>
   have hc := cost_call_power A e j
   rw [complement_card] at hc
   simp only [WordStep.matrix,Packing.embeddedCall_eq]
   simp only [List.length_cons,wordCalls,List.map_cons,List.sum_cons,WordStep.calls]
   change _≤(W.length+1)*Q^j+(1+wordCalls W)*sectorCost _ _ _ _
   exact (Nat.add_le_add ih hc).trans (by simp only [Nat.add_mul,one_mul]; omega)
end Amplification
end ExactFourier

end
end

section
noncomputable section
open scoped Kronecker
namespace ExactFourier.Amplification
open CircuitCost TensorAxis

theorem normalized_add {q : ℕ} (hq : 0<q) (A : Matrix (Fin q) (Fin q) ℂ) (k l : ℕ) :
 normalizedCost A (k+l)≤normalizedCost A k+normalizedCost A l := by
 have hqR : (q : ℝ) ≠ 0 := by positivity
 have hc := cost_tensor (power A k) (power A l)
 rw [← power_append, cost_reindex] at hc
 simp only [card_space,Fintype.card_fin] at hc
 have hcR : (cost (power A (k+l)) : ℝ) ≤
   (q : ℝ)^l*(cost (power A k) : ℝ)+(q : ℝ)^k*(cost (power A l) : ℝ) := by exact_mod_cast hc
 dsimp only [normalizedCost]
 rw [div_le_iff₀ (by positivity : (0 : ℝ)<(q : ℝ)^(k+l))]
 have he : (cost (power A k) / (q : ℝ)^k + cost (power A l) / (q : ℝ)^l) * (q : ℝ)^(k+l) =
    (q : ℝ)^l*cost (power A k)+(q : ℝ)^k*cost (power A l) := by
  rw [pow_add]; field_simp
 rw [he]
 exact hcR

theorem normalized_linear {q : ℕ} (hq : 0<q) (A : Matrix (Fin q) (Fin q) ℂ) (k : ℕ) :
 normalizedCost A k≤2*q*k := by
 have hc := cost_le (power A k) (TypedDAG.tensorPower A k) (TypedDAG.eval_tensorPower A k)
 rw [TypedDAG.size_tensorPower,Fintype.card_fin] at hc
 have hcR : (cost (power A k) : ℝ)≤2*q*k*(q : ℝ)^k := by exact_mod_cast hc
 exact (div_le_iff₀ (by positivity : (0 : ℝ)<(q : ℝ)^k)).mpr hcR

theorem normalized_word {q b : ℕ} (hq : 0<q) (A : Matrix (Fin q) (Fin q) ℂ)
 (hb : 1≤b) (W : List (WordStep A (q^b))) (hW : wordMatrix W=tensorPower A b) (j : ℕ) :
 normalizedCost A (b*j) ≤ W.length+(wordCalls W : ℝ)*
 avg ((q : ℝ)/(q^b : ℕ)) (normalizedCost A) j 0 := by
 have hqQ : q≤q^b := Nat.le_self_pow (by omega : b≠0) q
 have hc := cost_word_power A W j
 rw [hW,← source_power_reindex,cost_reindexed_power,← cost_group] at hc
 have he : q+(q^b-q)=q^b := by omega
 have ha := sectorCost_avg (fun k=>cost (power A k)) (s := q^b-q) hq j 0
 simp only [pow_zero,one_mul] at ha
 have heR : (q : ℝ)+(q^b-q : ℕ)=(q^b : ℕ) := by exact_mod_cast he
 rw [heR] at ha
 have hcR : (cost (power A (b*j)) : ℝ)≤W.length*((q^b : ℕ) : ℝ)^j+
 (wordCalls W : ℝ)*(sectorCost (fun k=>cost (power A k)) (q^b-q) j 0 : ℝ) := by exact_mod_cast hc
 rw [ha] at hcR
 change (cost (power A (b*j)) : ℝ)/(q : ℝ)^(b*j) ≤
   W.length+(wordCalls W : ℝ)*avg ((q : ℝ)/(q^b : ℕ))
   (fun i => (cost (power A i) : ℝ)/(q : ℝ)^i) j 0
 rw [div_le_iff₀ (by positivity : (0 : ℝ)<(q : ℝ)^(b*j))]
 push_cast at hcR ⊢
 rw [pow_mul]
 nlinarith only [hcR]

theorem normalized_recurrence {q b : ℕ} (hq : 0<q) (A : Matrix (Fin q) (Fin q) ℂ)
 (hb : 1≤b) (W : List (WordStep A (q^b))) (hW : wordMatrix W=tensorPower A b) (k : ℕ) :
 normalizedCost A k ≤ (W.length+2*q*b : ℝ)+(wordCalls W : ℝ)*
 avg ((q : ℝ)/(q^b : ℕ)) (normalizedCost A) (k/b) 0 := by
 have hsum := normalized_add hq A (b*(k/b)) (k%b)
 rw [Nat.mul_comm b (k/b),Nat.div_add_mod'] at hsum
 rw [Nat.mul_comm (k/b) b] at hsum
 have hw := normalized_word hq A hb W hW (k/b)
 have hr := normalized_linear hq A (k%b)
 have hmod : ((k%b : ℕ) : ℝ)≤b := by exact_mod_cast (Nat.mod_lt k (by omega : 0<b)).le
 have hn : (0 : ℝ)≤2*q := by positivity
 nlinarith
end ExactFourier.Amplification

end
end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.AmplificationMaster
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
noncomputable section
open Filter Topology
namespace ExactFourier.Amplification

theorem saving_exponent {g ρ : ℝ} (hρ : 0<ρ) (hs : g*ρ<1) :
 ∃ a : ℝ,0<a ∧ a<1 ∧ g*ρ^a<1 := by
 have ht : Tendsto (fun a : ℝ=>g*ρ^a) (𝓝 1) (𝓝 (g*ρ)) := by
  simpa only [Real.rpow_one] using (tendsto_const_nhds (x := g)).mul (Real.continuousAt_const_rpow (b := 1) hρ.ne')
 have hv := ht.eventually_lt_const hs
 have hp : ∀ᶠ a : ℝ in 𝓝 1,0<a := Ioi_mem_nhds zero_lt_one
 obtain ⟨a,ha,ha0,haS⟩ := (hp.and hv).exists_lt
 exact ⟨a,ha0,ha,haS⟩

theorem recurrence_bound (f : ℕ→ℝ) {b : ℕ} {p g C₀ : ℝ}
 (hb : 2≤b) (hp : 0<p) (hp1 : p≤1) (hg : 0≤g) (hC₀ : 0≤C₀)
 (hs : g*(p/b)<1)
 (hf : ∀ k,f k≤C₀+g*avg p f (k/b) 0) :
 ∃ a C : ℝ,0<a ∧ a<1 ∧ 0<C ∧ ∀ k,f k≤C*(k+1 : ℝ)^a := by
 let ρ : ℝ := p/b
 have hbR : (0 : ℝ)<b := by exact_mod_cast (show 0<b by omega)
 have hρ : 0<ρ := div_pos hp hbR
 obtain ⟨a,ha0,ha1,haS⟩ := saving_exponent hρ hs
 obtain ⟨γ,hγ0,hγ1⟩ := exists_between haS
 have hlim : Tendsto (fun k : ℕ=>g*((ρ*k+1)/(k+1))^a) atTop (𝓝 (g*ρ^a)) := by
  have hbase : Tendsto (fun k : ℕ=>(ρ*k+1)/(k+1)) atTop (𝓝 ρ) := by
   simpa only [one_mul,div_one,add_comm] using
    (tendsto_add_mul_div_add_mul_atTop_nhds (1 : ℝ) 1 ρ (show (1:ℝ)≠0 by norm_num))
  exact tendsto_const_nhds.mul ((Real.continuousAt_rpow_const ρ a (Or.inl hρ.ne')).tendsto.comp hbase)
 obtain ⟨k₀,hk₀⟩ := eventually_atTop.1 (hlim.eventually_lt_const hγ0)
 let K := max k₀ 1
 let S := ∑ i∈Finset.range K,max (f i) 0
 let C := C₀/(1-γ)+S+1
 have hγ : 0<1-γ := by linarith
 have hS : 0≤S := Finset.sum_nonneg (fun i hi=>le_max_right _ _)
 have hCdiv : 0≤C₀/(1-γ) := div_nonneg hC₀ hγ.le
 have hC : 0<C := by dsimp [C]; linarith
 have hCbase : C₀≤C*(1-γ) := by
  have he : C₀/(1-γ)*(1-γ)=C₀ := div_mul_cancel₀ _ hγ.ne'
  have hh : C₀/(1-γ)≤C := by dsimp [C]; linarith
  nlinarith
 refine ⟨a,C,ha0,ha1,hC,?_⟩
 intro k
 induction k using Nat.strong_induction_on with
 | h k ih =>
  have hpw : 1≤(k+1 : ℝ)^a := by
   exact Real.one_le_rpow (by have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith) ha0.le
  by_cases hk : k<K
  · have hsmall : f k≤S := by
     exact (le_max_left _ _).trans (Finset.single_le_sum (fun i hi=>le_max_right (f i) 0) (Finset.mem_range.mpr hk))
    have hSC : S≤C := by dsimp [C]; linarith
    exact (hsmall.trans hSC).trans (le_mul_of_one_le_right hC.le hpw)
  · have hkK : K≤k := by omega
    have hkpos : 0<k := by dsimp [K] at hkK; omega
    have hj : k/b<k := Nat.div_lt_self hkpos (by omega)
    have havg := avg_mono hp.le hp1 f (fun i=>C*(i+1 : ℝ)^a) (k/b) 0 (by
     intro i _ hi
     exact ih i (by omega))
    rw [avg_const_mul] at havg
    have havg2 := avg_rpow hp.le hp1 ha0.le ha1.le (k/b) 0
    simp only [Nat.cast_zero,zero_add] at havg2
    have hjp : p*(k/b : ℕ)≤ρ*k := by
     have hn : (k/b : ℕ)*b≤k := Nat.div_mul_le_self _ _
     have hn' : ((k/b : ℕ) : ℝ)*(b : ℝ)≤k := by exact_mod_cast hn
     dsimp [ρ]
     rw [div_mul_eq_mul_div]
     apply (le_div_iff₀ hbR).mpr
     nlinarith
    have hpow := Real.rpow_le_rpow (show 0≤p*(k/b : ℕ)+1 by positivity) (show p*(k/b : ℕ)+1 ≤ ρ*k+1 by linarith) ha0.le
    have hco := (hk₀ k (le_trans (le_max_left _ _) hkK)).le
    rw [Real.div_rpow (by positivity) (by positivity) a,← mul_div_assoc] at hco
    have hden : 0<(k+1 : ℝ)^a := Real.rpow_pos_of_pos (by positivity) _
    have hco' := (div_le_iff₀ hden).mp hco
    have hbound : f k≤C₀+g*(C*(ρ*k+1)^a) := by
     apply (hf k).trans
     exact add_le_add_right (mul_le_mul_of_nonneg_left (havg.trans
       (mul_le_mul_of_nonneg_left (havg2.trans hpow) hC.le)) hg) C₀
    have hCg := mul_le_mul_of_nonneg_left hco' hC.le
    have hlast : C₀+C*γ*(k+1 : ℝ)^a≤C*(k+1 : ℝ)^a := by
     have hh := mul_le_mul_of_nonneg_left hpw (mul_nonneg hC.le hγ.le)
     nlinarith
    nlinarith
end ExactFourier.Amplification

end
end

section
noncomputable section
namespace ExactFourier.Amplification
open CircuitCost TensorAxis
/-- Tensor amplification for the literal finite winning word, with charged scalars. -/
theorem tensor_amplification {q b : ℕ} (A : Matrix (Fin q) (Fin q) ℂ)
 (hb : 2≤b) (W : List (WordStep A (q^b))) (hW : wordMatrix W=tensorPower A b)
 (hw : wordCalls W<b*q^(b-1)) :
 ∃ a C : ℝ,0<a ∧ a<1 ∧ 0<C ∧ ∀ k,
 (cost (power A k) : ℝ)≤C*(q : ℝ)^k*(k+1 : ℝ)^a := by
 have hq : 0<q := by
  by_contra h
  have he : q=0 := by omega
  simp only [he,zero_pow (by omega : b-1≠0),mul_zero] at hw
  omega
 have hb0 : b≠0 := by omega
 have hbR : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
 have hqR : (0:ℝ)<q := by exact_mod_cast hq
 have hp : (0:ℝ)<(q : ℝ)/(q^b : ℕ) := by positivity
 have hp1 : (q : ℝ)/(q^b : ℕ)≤1 := by
  apply (div_le_one (by positivity)).mpr
  exact_mod_cast Nat.le_self_pow hb0 q
 have hs : (wordCalls W : ℝ)*(((q : ℝ)/(q^b : ℕ))/b)<1 := by
  have hwR : (wordCalls W : ℝ)<b*(q : ℝ)^(b-1) := by exact_mod_cast hw
  have he : (q : ℝ)^b=(q : ℝ)^(b-1)*q := by
   conv_lhs => rw [show b=b-1+1 by omega,pow_succ]
  push_cast
  rw [he]
  field_simp
  nlinarith
 obtain ⟨a,C,ha0,ha1,hC,hbound⟩ := recurrence_bound (normalizedCost A) hb hp hp1
  (Nat.cast_nonneg _) (show (0:ℝ)≤W.length+2*q*b by positivity) hs
  (normalized_recurrence hq A (by omega) W hW)
 refine ⟨a,C,ha0,ha1,hC,fun k=>?_⟩
 have hh := (div_le_iff₀ (pow_pos hqR k)).mp (hbound k)
 nlinarith only [hh]
end ExactFourier.Amplification

end
end

section
noncomputable section
namespace ExactFourier
variable {q : ℕ} (A : Matrix (Fin q) (Fin q) ℂ)

variable {A} {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

namespace AFrame
theorem mono (M : Matrix α α ℂ) (hm : MonomialMatrix M) : AFrame A M :=
 ⟨1,M,AParallel.identity,hm,by simp⟩
theorem atom_mono (M : Matrix (Fin q) (Fin q) ℂ) (hm : MonomialMatrix M) : AFrame A (A*M) :=
 ⟨A,M,AParallel.atom,hm,rfl⟩
theorem sum {M : Matrix α α ℂ} {N : Matrix β β ℂ} (hM : AFrame A M) (hN : AFrame A N) :
 AFrame A (Matrix.fromBlocks M 0 0 N) := by
 obtain ⟨B,Q,hB,hQ,rfl⟩ := hM.exists_factors
 obtain ⟨C,R,hC,hR,rfl⟩ := hN.exists_factors
 exact ⟨_,_,hB.sum hC,hQ.directSum hR,by simp [Matrix.fromBlocks_multiply]⟩
end AFrame

namespace AGenerated
theorem identity (d : ℕ) : AGenerated A (1 : Matrix α α ℂ) d := by
 refine ⟨List.replicate d 1,by simp,by simp,?_⟩
 intro X hX
 have hx := (List.mem_replicate.mp hX).2
 rw [hx]; exact AFrame.mono _ MonomialMatrix.one

theorem frame {M : Matrix α α ℂ} (h : AFrame A M) : AGenerated A M 1 :=
 ⟨[M],rfl,by simp,by simpa using h⟩
theorem mono (M : Matrix α α ℂ) (hm : MonomialMatrix M) : AGenerated A M 1 := frame (AFrame.mono _ hm)

theorem mul {M N : Matrix α α ℂ} {d e : ℕ} (hM : AGenerated A M d) (hN : AGenerated A N e) :
 AGenerated A (M*N) (d+e) := by
 obtain ⟨L,hL,hp,hr⟩ := hM
 obtain ⟨K,hK,hq,hs⟩ := hN
 refine ⟨L++K,by simp [hL,hK],by simp [hp,hq],?_⟩
 intro X hX
 rcases List.mem_append.mp hX with hX|hX
 · exact hr X hX
 · exact hs X hX

theorem weaken {M : Matrix α α ℂ} {d e : ℕ} (h : AGenerated A M d) (hde : d≤e) : AGenerated A M e := by
 have hh := h.mul (identity (A := A) (α := α) (e-d))
 simpa only [mul_one,Nat.add_sub_of_le hde] using hh

theorem reindex {M : Matrix α α ℂ} {d : ℕ} (h : AGenerated A M d) (e : α≃β) :
 AGenerated A (Matrix.reindex e e M) d := by
 obtain ⟨L,hL,hp,hr⟩ := h
 refine ⟨L.map (Matrix.reindex e e),by simp [hL],?_,?_⟩
 · rw [← hp]
   exact (Matrix.reindexAlgEquiv ℂ ℂ e).toMonoidHom.map_list_prod L |>.symm
 · intro X hX
   obtain ⟨Y,hY,rfl⟩ := List.mem_map.mp hX
   exact (hr Y hY).reindex e

theorem sum {M : Matrix α α ℂ} {N : Matrix β β ℂ} {d : ℕ}
 (hM : AGenerated A M d) (hN : AGenerated A N d) : AGenerated A (Matrix.fromBlocks M 0 0 N) d := by
 obtain ⟨L,hL,hp,hr⟩ := hM
 obtain ⟨K,hK,hq,hs⟩ := hN
 refine ⟨Round.joint L K,(Round.joint_length L K (hL.trans hK.symm)).trans hL,?_,?_⟩
 · rw [Round.joint_prod L K (hL.trans hK.symm),hp,hq]
 · exact Round.joint_all L K (AFrame A) (AFrame A) (AFrame A) hr hs
      (fun _ _ h h' => h.sum h')

theorem embed {M : Matrix α α ℂ} {d : ℕ} (h : AGenerated A M d) (e : α↪β) :
 AGenerated A (Embedded.matrix e M) d :=
 (h.sum (identity d)).reindex (Embedded.coordinates e)

theorem from_pattern {M : Matrix (Fin q) (Fin q) ℂ} {h : ℕ}
 (hp : PositiveGeneration.Pattern A h M) : AGenerated A M (h+1) := by
 induction hp with
 | zero M hm => exact mono M hm
 | @succ h H hp M hm ih =>
  have hh := ih.mul (frame (AFrame.atom_mono M hm))
  simpa only [mul_assoc] using hh
end AGenerated
end ExactFourier

end
end

section
noncomputable section
open scoped Kronecker
namespace ExactFourier
namespace ParallelTensorCost
open CircuitCost TensorAxis
variable {q : ℕ} {A : Matrix (Fin q) (Fin q) ℂ} {a C : ℝ}
 {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
 [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem Good.reindex {M : Matrix α α ℂ} {m : ℕ} (hg : Good (A := A) (a := a) (C := C) M m)
 (e : α≃β) : Good (A := A) (a := a) (C := C) (Matrix.reindex e e M) m := by
 intro k
 have he := reindex_tensor e (Equiv.refl (Space (Fin q) k)) M (power A k)
 simp only [Matrix.reindex_refl_refl,Matrix.kronecker] at he
 rw [←he,cost_reindex,← Fintype.card_congr e]
 exact hg k

theorem Good.parallel (ha : 0≤a) (hC : 0≤C)
 {M : Matrix α α ℂ} {m : ℕ} (hg : Good (A := A) (a := a) (C := C) M m)
 {N : Matrix β β ℂ} (hN : AParallel A N) :
 Good (A := A) (a := a) (C := C) (M⊗ₖN) (m+1) := by
 induction hN with
 | @identity β _ _ =>
  intro k
  rw [tensor_exchange]
  have h1 : (cost ((M⊗ₖpower A k)⊗ₖ(1 : Matrix β β ℂ)) : ℝ)≤Fintype.card β*cost (M⊗ₖpower A k) := by
   exact_mod_cast tensor_one_le (β := β) (M⊗ₖpower A k)
  have h2 := mul_le_mul_of_nonneg_left (hg k) (Nat.cast_nonneg (Fintype.card β) : (0:ℝ)≤_)
  have hp : (m+k+1 : ℝ)^a≤(m+1+k+1 : ℝ)^a := Real.rpow_le_rpow (by positivity) (by linarith) ha
  have h3 := mul_le_mul_of_nonneg_left hp (show (0:ℝ)≤C*Fintype.card α*Fintype.card β*(q : ℝ)^k by positivity)
  simp only [Fintype.card_prod,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  nlinarith only [h1,h2,h3]
 | atom =>
  intro k
  rw [tensor_exchange,tensor_assoc]
  change (cost (M⊗ₖpower A (k+1)) : ℝ)≤_
  have hh := hg (k+1)
  simpa [Fintype.card_prod,pow_succ,Nat.cast_add,Nat.cast_one,Nat.cast_mul,mul_assoc,mul_left_comm,mul_comm,add_assoc,add_left_comm,add_comm] using hh
 | @reindex β γ _ _ _ _ e N hN ih =>
  have he := reindex_tensor (Equiv.refl α) e M N
  simp only [Matrix.reindex_refl_refl,Matrix.kronecker] at he
  rw [←he]
  exact ih.reindex _
 | @sum β γ _ _ _ _ N P hN hP ihN ihP =>
  intro k
  have hcost : cost ((M⊗ₖMatrix.fromBlocks N 0 0 P)⊗ₖpower A k)≤
   cost ((M⊗ₖN)⊗ₖpower A k)+cost ((M⊗ₖP)⊗ₖpower A k) := by
   rw [tensor_exchange,tensor_comm]
   have hh := tensor_sum N P (M⊗ₖpower A k)
   rw [tensor_comm N,tensor_comm P,← tensor_exchange M N,← tensor_exchange M P] at hh
   exact hh
  have hh : (cost ((M⊗ₖMatrix.fromBlocks N 0 0 P)⊗ₖpower A k) : ℝ)≤
   cost ((M⊗ₖN)⊗ₖpower A k)+cost ((M⊗ₖP)⊗ₖpower A k) := by exact_mod_cast hcost
  have hn := ihN k
  have hp := ihP k
  simp only [Fintype.card_prod,Fintype.card_sum,Nat.cast_mul,Nat.cast_add] at hn hp ⊢
  nlinarith only [hh,hn,hp]

end ParallelTensorCost
end ExactFourier

end
end

section
noncomputable section
open scoped Kronecker
namespace ExactFourier
namespace PiTensor

theorem splitFirst_matrix {n : ℕ} (D : Fin (n+1)→Type)
 [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)] (M : ∀ i,Matrix (D i) (D i) ℂ) :
 Matrix.reindex (splitFirst D) (splitFirst D) (matrix M)=M 0⊗ₖmatrix (fun i : Fin n=>M i.succ) := by
 ext x y
 change (∏ i,M i (Fin.cases x.1 x.2 i) (Fin.cases y.1 y.2 i)) =
   M 0 x.1 y.1 * ∏ i : Fin n,M i.succ (x.2 i) (y.2 i)
 rw [Fin.prod_univ_succ]
 rfl

theorem monomial {ι : Type} [Fintype ι] [DecidableEq ι]
 {D : ι→Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
 (M : ∀ i,Matrix (D i) (D i) ℂ) (hM : ∀ i,MonomialMatrix (M i)) : MonomialMatrix (matrix M) := by
 choose s d hd hs using hM
 refine ⟨Equiv.piCongrRight s,fun y=>∏ i,d i (y i),fun y=>Finset.prod_ne_zero_iff.mpr (fun i _=>hd i (y i)),?_⟩
 intro x y
 by_cases h : x=Equiv.piCongrRight s y
 · subst x
   simp [matrix,hs,Equiv.piCongrRight_apply]
 · rw [ite_eq_right h]
   obtain ⟨i,hi⟩ := Function.ne_iff.mp h
   apply Finset.prod_eq_zero (Finset.mem_univ i)
   have hi' : x i≠s i (y i) := hi
   simp [hs,hi']
end PiTensor

namespace ParallelTensorCost
open CircuitCost TensorAxis
variable {q : ℕ} {A : Matrix (Fin q) (Fin q) ℂ} {a C : ℝ}
 (ha : 0≤a) (hC : 0≤C)
 (amp : ∀ k,(cost (power A k) : ℝ)≤C*(q : ℝ)^k*(k+1 : ℝ)^a)

include ha hC amp
theorem pi_good (n : ℕ) (D : Fin n→Type) [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
 (M : ∀ i,Matrix (D i) (D i) ℂ) (hM : ∀ i,AParallel A (M i)) :
 Good (A := A) (a := a) (C := C) (PiTensor.matrix M) n := by
 induction n with
 | zero =>
  have he : PiTensor.matrix M=1 := by ext x y; simp [PiTensor.matrix,Matrix.one_apply,Subsingleton.elim x y]
  rw [he]
  intro k
  rw [tensor_comm]
  have hc : Fintype.card (∀ i : Fin 0,D i)=1 := Fintype.card_ofSubsingleton (fun i=>Fin.elim0 i)
  have hh : (cost (power A k⊗ₖ(1 : Matrix (∀ i,D i) (∀ i,D i) ℂ)) : ℝ)≤cost (power A k) := by
   exact_mod_cast (by simpa [hc] using tensor_one_le (β := ∀ i,D i) (power A k))
  simpa [hc] using hh.trans (amp k)
 | succ n ih =>
  have hg := ih (fun i=>D i.succ) (fun i=>M i.succ) (fun i=>hM i.succ)
  have hh := hg.parallel ha hC (hM 0)
  have he : Matrix.reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _)
   (PiTensor.matrix (fun i : Fin n=>M i.succ)⊗ₖM 0)=M 0⊗ₖPiTensor.matrix (fun i : Fin n=>M i.succ) := by
   ext i j; exact mul_comm _ _
  have hh := hh.reindex (Equiv.prodComm _ _)
  rw [he,← PiTensor.splitFirst_matrix D M] at hh
  have hh := hh.reindex (PiTensor.splitFirst D).symm
  rw [reindex_inverse] at hh
  exact hh

theorem pi_cost (n : ℕ) (D : Fin n→Type) [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
 (M : ∀ i,Matrix (D i) (D i) ℂ) (hM : ∀ i,AParallel A (M i)) :
 (cost (PiTensor.matrix M) : ℝ)≤C*Fintype.card (∀ i,D i)*(n+1 : ℝ)^a := by
 have hh := pi_good ha hC amp n D M hM 0
 simpa [power,tensor_punit] using hh
end ParallelTensorCost
end ExactFourier

end
end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.PairFamilies
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
noncomputable section
namespace ExactFourier
namespace PairFamily
variable {σ τ α β : Type} [Fintype σ] [Fintype τ] [Fintype α] [Fintype β]
 [DecidableEq σ] [DecidableEq τ] [DecidableEq α] [DecidableEq β]

theorem sum_blocks
    {σ : Type} {τ : Type} [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ] (H : σ→Matrix (Fin 2) (Fin 2) ℂ) (K : τ→Matrix (Fin 2) (Fin 2) ℂ) :
 Matrix.reindex sumEquiv sumEquiv (Matrix.blockDiagonal' (Sum.elim H K))=
 Matrix.fromBlocks (Matrix.blockDiagonal' H) 0 0 (Matrix.blockDiagonal' K) := by
 ext i j
 cases i with
 | inl i => cases j with
   | inl j => simp [Matrix.reindex_apply,sumEquiv,Matrix.blockDiagonal'_apply]
   | inr j => simp [Matrix.reindex_apply,sumEquiv,Matrix.blockDiagonal'_apply]
 | inr i => cases j with
   | inl j => simp [Matrix.reindex_apply,sumEquiv,Matrix.blockDiagonal'_apply]
   | inr j => simp [Matrix.reindex_apply,sumEquiv,Matrix.blockDiagonal'_apply]

theorem sub_blocks (S : Set σ) [DecidablePred (·∈S)]
 (H : σ→Matrix (Fin 2) (Fin 2) ℂ) :
 Embedded.matrix (subEmbedding S) (Matrix.blockDiagonal' (fun i : S=>H i))=
 Matrix.blockDiagonal' (fun i=>if i∈S then H i else 1) := by
 ext ⟨i,x⟩ ⟨j,y⟩
 by_cases hi : i∈S
 · by_cases hj : j∈S
   · change Embedded.matrix (subEmbedding S) _ (subEmbedding S ⟨⟨i,hi⟩,x⟩)
       (subEmbedding S ⟨⟨j,hj⟩,y⟩)=_
     rw [Embedded.matrix_on]
     by_cases hij : i=j
     · subst j; simp [hi]
     · simp [Matrix.blockDiagonal'_apply,hij,Subtype.ext_iff]
   · rw [Embedded.matrix_off_col]
     · have hij : i≠j := by rintro rfl; exact hj hi
       simp [Matrix.blockDiagonal'_apply,hij]
     · rintro ⟨⟨⟨j',hj'⟩,y'⟩,he⟩
       have := congrArg Sigma.fst he
       change j'=j at this
       exact hj (this ▸ hj')
 · rw [Embedded.matrix_off_row]
   · by_cases hij : i=j
     · subst j; simp [Matrix.blockDiagonal'_apply,hi,Matrix.one_apply]
     · simp [Matrix.blockDiagonal'_apply,hij]
   · rintro ⟨⟨⟨i',hi'⟩,x'⟩,he⟩
     have := congrArg Sigma.fst he
     change i'=i at this
     exact hi (this ▸ hi')

theorem split_blocks (S : Set σ) [DecidablePred (·∈S)]
 (H : σ→Matrix (Fin 2) (Fin 2) ℂ) :
 Matrix.blockDiagonal' H=
 Embedded.matrix (subEmbedding S) (Matrix.blockDiagonal' (fun i : S=>H i)) *
 Embedded.matrix (subEmbedding Sᶜ) (Matrix.blockDiagonal' (fun i : (Sᶜ : Set σ)=>H i)) := by
 rw [sub_blocks,sub_blocks,← Matrix.blockDiagonal'_mul]
 congr 1
 funext i
 by_cases hi : i∈S <;> simp [hi]
end PairFamily

attribute [instance] PairFamily.finite PairFamily.dec
namespace PairFamily
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
theorem empty_matrix : (empty : PairFamily α).matrix=1 := by
 have he : Matrix.blockDiagonal' (empty : PairFamily α).pairs=1 := by
  ext ⟨i,x⟩; exact Fin.elim0 i
 rw [matrix,he,Embedded.matrix_one]

theorem pair_matrix (H : Matrix (Fin 2) (Fin 2) ℂ) (hu : IsUnit H) : (pair H hu).matrix=H := by
 ext i j
 change Embedded.matrix (pair H hu).position _ ((pair H hu).position ⟨(0 : Fin 1),i⟩) ((pair H hu).position ⟨(0 : Fin 1),j⟩)=_
 rw [Embedded.matrix_on]
 change Matrix.blockDiagonal' (fun _ : Fin 1=>H) ⟨0,i⟩ ⟨0,j⟩=H i j
 simp

theorem reindex_matrix (P : PairFamily α) (e : α≃β) :
 (P.reindex e).matrix=Matrix.reindex e e P.matrix := by
 rw [matrix,reindex,← Embedded.matrix_comp,Embedded.matrix_equiv]
 rfl

theorem sum_matrix (P : PairFamily α) (Q : PairFamily β) :
 (P.sum Q).matrix=Matrix.fromBlocks P.matrix 0 0 Q.matrix := by
 rw [matrix,sum,← Embedded.matrix_comp,Embedded.matrix_equiv,sum_blocks,Embedded.matrix_sumMap]
 rfl

theorem card_le (P : PairFamily α) : 2*Fintype.card P.index≤Fintype.card α := by
 have h := Fintype.card_le_of_injective P.position P.position.injective
 simpa [Fintype.card_sigma,Nat.mul_comm] using h
end PairFamily

namespace Round
variable {α : Type} [Fintype α] [DecidableEq α]
theorem pair_rep {M : Matrix α α ℂ} (h : Round M) :
 ∃ P : PairFamily α,∃ Q : Matrix α α ℂ,MonomialMatrix Q ∧ M=P.matrix*Q := by
 induction h with
 | mono M h => exact ⟨PairFamily.empty,M,h,by rw [PairFamily.empty_matrix,one_mul]⟩
 | pair M h => exact ⟨PairFamily.pair M h,1,MonomialMatrix.one,by rw [PairFamily.pair_matrix,mul_one]⟩
 | reindex e h ih =>
  obtain ⟨P,Q,hQ,rfl⟩ := ih
  exact ⟨P.reindex e,Matrix.reindex e e Q,hQ.reindex e,by rw [PairFamily.reindex_matrix]; exact (Matrix.reindexAlgEquiv ℂ ℂ e).map_mul _ _⟩
 | sum h h' ih ih' =>
  obtain ⟨P,Q,hQ,rfl⟩ := ih
  obtain ⟨P',Q',hQ',rfl⟩ := ih'
  exact ⟨P.sum P',Matrix.fromBlocks Q 0 0 Q',hQ.directSum hQ',by rw [PairFamily.sum_matrix]; simp [Matrix.fromBlocks_multiply]⟩
end Round
end ExactFourier

end
end

section
noncomputable section
namespace ExactFourier.AGenerated
variable {q : ℕ} {A : Matrix (Fin q) (Fin q) ℂ}

theorem blocks_fin (n : ℕ) (D : Fin n→Type) [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
 (M : ∀ i,Matrix (D i) (D i) ℂ) (d : ℕ) (hM : ∀ i,AGenerated A (M i) d) :
 AGenerated A (Matrix.blockDiagonal' M) d := by
 induction n with
 | zero =>
  have he : Matrix.blockDiagonal' M=(1 : Matrix (Σ i,D i) (Σ i,D i) ℂ) := by
   ext ⟨i,x⟩; exact Fin.elim0 i
  rw [he]
  exact identity d
 | succ n ih =>
  have h := (hM 0).sum (ih (fun i=>D i.succ) (fun i=>M i.succ) (fun i=>hM i.succ))
  have he : Matrix.reindex (sigmaFinSucc D).symm (sigmaFinSucc D).symm
   (Matrix.fromBlocks (M 0) 0 0 (Matrix.blockDiagonal' (fun i : Fin n=>M i.succ)))=
   Matrix.blockDiagonal' M := by
   ext ⟨i,x⟩ ⟨j,y⟩
   refine Fin.cases ?_ (fun i=>?_) i x <;> intro x <;>
    refine Fin.cases ?_ (fun j=>?_) j y <;> intro y <;>
    simp [Matrix.reindex_apply,sigmaFinSucc,Matrix.blockDiagonal'_apply,Fin.succ_ne_zero,eq_comm]
  rw [← he]
  exact h.reindex _

theorem blocks {σ : Type} [Fintype σ] [DecidableEq σ]
 (D : σ→Type) [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
 (M : ∀ i,Matrix (D i) (D i) ℂ) (d : ℕ) (hM : ∀ i,AGenerated A (M i) d) :
 AGenerated A (Matrix.blockDiagonal' M) d := by
 let e := (Fintype.equivFin σ).symm
 let f : (Σ i : Fin (Fintype.card σ),D (e i))≃(Σ i,D i) := Equiv.sigmaCongrLeft e
 have h := blocks_fin (Fintype.card σ) (fun i=>D (e i)) (fun i=>M (e i)) d (fun i=>hM (e i))
 have he : Matrix.reindex f f (Matrix.blockDiagonal' (fun i=>M (e i)))=Matrix.blockDiagonal' M := by
  ext x y
  obtain ⟨⟨i,x⟩,rfl⟩ := f.surjective x
  obtain ⟨⟨j,y⟩,rfl⟩ := f.surjective y
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  change Matrix.blockDiagonal' (fun i=>M (e i)) ⟨i,x⟩ ⟨j,y⟩ =
   Matrix.blockDiagonal' M ⟨e i,x⟩ ⟨e j,y⟩
  by_cases hij : i=j
  · subst j; simp [Matrix.blockDiagonal'_apply]
  · simp [Matrix.blockDiagonal'_apply,hij,e.injective.ne hij]
 rw [← he]
 exact h.reindex f

end ExactFourier.AGenerated

end
end

section
noncomputable section
namespace ExactFourier
namespace PairFamily
variable {q h : ℕ} {A : Matrix (Fin q) (Fin q) ℂ}
 (hq : 2≤q) (gen : ∀ M : Matrix (Fin q) (Fin q) ℂ,IsUnit M → PositiveGeneration.Pattern A h M)
variable {σ α : Type} [Fintype σ] [Fintype α] [DecidableEq σ] [DecidableEq α]

include hq gen
theorem one_batch (H : σ→Matrix (Fin 2) (Fin 2) ℂ) (hH : ∀ i,IsUnit (H i))
 (e : (Σ _ : σ,Fin 2) ↪ α) (hc : q*Fintype.card σ≤Fintype.card α) :
 AGenerated A (Embedded.matrix e (Matrix.blockDiagonal' H)) (h+1) := by
 let f : Fin 2 ↪ Fin q := Fin.castLEEmb hq
 let E := Embedded.sigmaEmbed (fun _ : σ=>f)
 obtain ⟨g,hg⟩ := Embedded.exists_completion E e (by simpa [Fintype.card_sigma,Nat.mul_comm] using hc)
 have hh := AGenerated.blocks (fun _ : σ=>Fin q) (fun i=>Embedded.matrix f (H i)) (h+1)
   (fun i=>AGenerated.from_pattern (gen _ (Embedded.unit f _ (hH i))))
 have hh := hh.embed g
 rw [← Embedded.matrix_sigmaEmbed,Embedded.matrix_comp,hg] at hh
 exact hh

theorem batches (b c : ℕ) (hc : q*c≤Fintype.card α)
 (H : σ→Matrix (Fin 2) (Fin 2) ℂ) (hH : ∀ i,IsUnit (H i))
 (e : (Σ _ : σ,Fin 2) ↪ α) (hs : Fintype.card σ≤b*c) :
 AGenerated A (Embedded.matrix e (Matrix.blockDiagonal' H)) (b*(h+1)) := by
 induction b generalizing σ with
 | zero =>
  have hs0 : Fintype.card σ=0 := by simpa using hs
  let : IsEmpty σ := Fintype.card_eq_zero_iff.mp hs0
  have he : Matrix.blockDiagonal' H=1 := by ext ⟨i,x⟩; exact isEmptyElim i
  rw [he,Embedded.matrix_one]
  exact AGenerated.identity _
 | succ b ih =>
  by_cases hs' : Fintype.card σ≤c
  · exact (one_batch hq gen H hH e ((Nat.mul_le_mul_left q hs').trans hc)).weaken
      (by nlinarith : h+1≤(b+1)*(h+1))
  · obtain ⟨S,hS,hSc⟩ := Finset.exists_subset_card_eq (show c≤(Finset.univ : Finset σ).card by simpa using (le_of_not_ge hs'))
    let T : Set σ := S
    have hT : Fintype.card T=c := by simpa [T] using hSc
    have hTc : Fintype.card (Tᶜ : Set σ)+c=Fintype.card σ := by
      rw [← hT]
      have ht : Fintype.card (Tᶜ : Set σ)=Fintype.card σ-Fintype.card T :=
        Fintype.card_subtype_compl (fun i=>i∈T)
      rw [ht]
      exact Nat.sub_add_cancel (Fintype.card_subtype_le _)
    have h1 := one_batch hq gen (fun i : T=>H i) (fun i=>hH i)
      ((subEmbedding T).trans e) (by simpa [hT] using hc)
    have h2 := ih (fun i : (Tᶜ : Set σ)=>H i) (fun i=>hH i)
      ((subEmbedding Tᶜ).trans e) (by nlinarith : Fintype.card (Tᶜ : Set σ)≤b*c)
    have he : Embedded.matrix e (Matrix.blockDiagonal' H)=
      Embedded.matrix ((subEmbedding T).trans e) (Matrix.blockDiagonal' (fun i : T=>H i)) *
      Embedded.matrix ((subEmbedding Tᶜ).trans e) (Matrix.blockDiagonal' (fun i : (Tᶜ : Set σ)=>H i)) := by
      rw [split_blocks T H,Embedded.matrix_mul,Embedded.matrix_comp,Embedded.matrix_comp]
    rw [he]
    convert h1.mul h2 using 1 ; ring

theorem generated (P : PairFamily α) (hr : 2*q≤Fintype.card α) :
 AGenerated A P.matrix (q*(h+1)) := by
 let c := Fintype.card α/q
 have hq0 : 0<q := lt_of_lt_of_le (by decide : 0<2) hq
 have hqc : q*c≤Fintype.card α := Nat.mul_div_le _ _
 have hs := P.card_le
 have hrem := Nat.mod_lt (Fintype.card α) hq0
 have hrdiv := Nat.div_add_mod (Fintype.card α) q
 have hbound : Fintype.card P.index≤q*c := by
  dsimp [c]
  nlinarith
 exact batches hq gen q c hqc P.pairs P.unit P.position hbound
end PairFamily

namespace Round
variable {q h : ℕ} {A : Matrix (Fin q) (Fin q) ℂ}
 {α : Type} [Fintype α] [DecidableEq α]
theorem generated (hq : 2≤q)
 (gen : ∀ M : Matrix (Fin q) (Fin q) ℂ,IsUnit M → PositiveGeneration.Pattern A h M)
 {M : Matrix α α ℂ} (hM : Round M) (hr : 2*q≤Fintype.card α) :
 AGenerated A M (q*(h+1)+1) := by
 obtain ⟨P,Q,hQ,rfl⟩ := hM.pair_rep
 exact (P.generated hq gen hr).mul (AGenerated.mono Q hQ)
end Round

namespace Layered
variable {q h : ℕ} {A : Matrix (Fin q) (Fin q) ℂ}
 {α : Type} [Fintype α] [DecidableEq α]
theorem generated (hq : 2≤q)
 (gen : ∀ M : Matrix (Fin q) (Fin q) ℂ,IsUnit M → PositiveGeneration.Pattern A h M)
 {M : Matrix α α ℂ} {d : ℕ} (hM : Layered M d) (hr : 2*q≤Fintype.card α) :
 AGenerated A M (d*(q*(h+1)+1)) := by
 obtain ⟨L,hL,rfl,hR⟩ := hM.rounds
 subst d
 clear hM
 induction L with
 | nil => simpa using AGenerated.identity (A := A) (α := α) 0
 | cons M L ih =>
  have h1 := (hR M (by simp)).generated hq gen hr
  have h2 := ih (fun X hX=>hR X (by simp [hX]))
  simpa [Nat.add_mul,Nat.add_comm] using h1.mul h2
end Layered
end ExactFourier

end
end

section
noncomputable section
namespace ExactFourier
namespace AGenerated
variable {q d : ℕ} {A : Matrix (Fin q) (Fin q) ℂ}
 {α : Type} [Fintype α] [DecidableEq α]

theorem zero {M : Matrix α α ℂ} (h : AGenerated A M 0) : M=1 := by
 obtain ⟨L,hL,rfl,hR⟩ := h
 have he : L=[] := List.length_eq_zero_iff.mp hL
 simp [he]

theorem succ {M : Matrix α α ℂ} (h : AGenerated A M (d+1)) :
 ∃ X Y : Matrix α α ℂ,AFrame A X ∧ AGenerated A Y d ∧ M=X*Y := by
 obtain ⟨L,hL,hp,hR⟩ := h
 cases L with
 | nil => simp at hL
 | cons X L =>
  refine ⟨X,L.prod,hR X (by simp),⟨L,by simpa using hL,rfl,fun Y hY=>hR Y (by simp [hY])⟩,?_⟩
  simpa using hp.symm
end AGenerated

namespace ParallelTensorCost
open CircuitCost TensorAxis
variable {q : ℕ} {A : Matrix (Fin q) (Fin q) ℂ} {a C : ℝ}
 (ha : 0≤a) (hC : 0≤C)
 (amp : ∀ k,(cost (power A k) : ℝ)≤C*(q : ℝ)^k*(k+1 : ℝ)^a)
include ha hC amp

theorem frames_cost (n : ℕ) (D : Fin n→Type) [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
 (M : ∀ i,Matrix (D i) (D i) ℂ) (hM : ∀ i,AFrame A (M i)) :
 (cost (PiTensor.matrix M) : ℝ)≤C*Fintype.card (∀ i,D i)*(n+1 : ℝ)^a+Fintype.card (∀ i,D i) := by
 choose B Q hB hQ he using fun i=>(hM i).exists_factors
 have he' : M=B*Q := funext he
 rw [he',PiTensor.mul]
 have h1 : (cost (PiTensor.matrix B*PiTensor.matrix Q) : ℝ)≤cost (PiTensor.matrix B)+cost (PiTensor.matrix Q) :=
  by exact_mod_cast cost_mul (PiTensor.matrix B) (PiTensor.matrix Q)
 have h2 := pi_cost ha hC amp n D B hB
 have h3 : (cost (PiTensor.matrix Q) : ℝ)≤Fintype.card (∀ i,D i) := by
  exact_mod_cast cost_monomial (PiTensor.matrix Q) (PiTensor.monomial Q hQ)
 linarith

theorem generated_cost (n d : ℕ) (D : Fin n→Type) [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
 (M : ∀ i,Matrix (D i) (D i) ℂ) (hM : ∀ i,AGenerated A (M i) d) :
 (cost (PiTensor.matrix M) : ℝ)≤d*(C*Fintype.card (∀ i,D i)*(n+1 : ℝ)^a+Fintype.card (∀ i,D i)) := by
 induction d generalizing M with
 | zero =>
  have he : M=1 := funext (fun i=>(hM i).zero)
  simp [he]
 | succ d ih =>
  choose X Y hX hY he using fun i=>(hM i).succ
  have he' : M=X*Y := funext he
  rw [he',PiTensor.mul]
  have h1 : (cost (PiTensor.matrix X*PiTensor.matrix Y) : ℝ)≤cost (PiTensor.matrix X)+cost (PiTensor.matrix Y) :=
    by exact_mod_cast cost_mul (PiTensor.matrix X) (PiTensor.matrix Y)
  have h2 := frames_cost ha hC amp n D X hX
  have h3 := ih Y hY
  push_cast
  nlinarith only [h1,h2,h3]

theorem layered_cost {h : ℕ} (hq : 2≤q)
 (gen : ∀ M : Matrix (Fin q) (Fin q) ℂ,IsUnit M → PositiveGeneration.Pattern A h M)
 (n d : ℕ) (D : Fin n→Type) [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
 (M : ∀ i,Matrix (D i) (D i) ℂ) (hM : ∀ i,Layered (M i) d)
 (hD : ∀ i,2*q≤Fintype.card (D i)) :
 (cost (PiTensor.matrix M) : ℝ)≤(d*(q*(h+1)+1) : ℕ)*
   (C*Fintype.card (∀ i,D i)*(n+1 : ℝ)^a+Fintype.card (∀ i,D i)) :=
 generated_cost ha hC amp n _ D M (fun i=>(hM i).generated hq gen (hD i))
end ParallelTensorCost
end ExactFourier

end
end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.MatrixRelabel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier
variable {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
theorem reindex_mulVec
    {α : Type} {β : Type} {γ : Type} {δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (e : β≃δ) (f : α≃γ) (M : Matrix β α ℂ) (x : γ→ℂ) :
 (Matrix.reindex e f M).mulVec x=(M.mulVec (x∘f))∘e.symm := by
 funext i
 simp only [Matrix.mulVec,dotProduct,Matrix.reindex_apply,Matrix.submatrix_apply,Function.comp_apply]
 exact (f.sum_comp (fun j=>M (e.symm i) (f.symm j)*x j)).symm.trans (by simp)
end ExactFourier

end

section
noncomputable section
namespace ExactFourier.RadixTwo

theorem butterfly_layer (n : ℕ) (ω : ℂ) (hω : ω≠0) : Layered (butterfly n ω) 1 := by
 let M := fun i : Fin n=>(!![1,ω^i.val;1,-ω^i.val] : Matrix (Fin 2) (Fin 2) ℂ)
 have hm : ∀ i,IsUnit (M i) := by
  intro i
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  rw [Matrix.det_fin_two]
  change 1 * (-ω^i.val) - ω^i.val * 1 ≠ 0
  have hh := pow_ne_zero i.val hω
  intro he; apply hh; linear_combination -1/2 * he
 have h := (Layered.blockDiagonal M 1 (fun i=>Layered.pair (M i) (hm i))).reindex (twoProdEquiv (Fin n))
 have he : Matrix.reindex (twoProdEquiv (Fin n)) (twoProdEquiv (Fin n)) (Matrix.blockDiagonal M)=butterfly n ω := by
  ext i j
  cases i <;> cases j <;>
   simp [twoProdEquiv,Matrix.reindex_apply,Matrix.blockDiagonal,M,butterfly,Matrix.one_apply,Matrix.diagonal_apply]
 rw [he] at h
 exact h

theorem dft_step (n : ℕ) (ω : ℂ) (hω : ω^n = -1) : dft (n+n) ω=
 Matrix.reindex finSumFinEquiv (paritySumEquiv n)
 (butterfly n ω*Matrix.fromBlocks (dft n (ω^2)) 0 0 (dft n (ω^2))) := by
 apply Matrix.mulVec_injective
 funext x
 rw [reindex_mulVec]
 have he := eval_split n ω hω x
 change eval (n+n) ω x=_
 rw [he]
 rw [← Matrix.mulVec_mulVec]
 funext i
 obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
 cases i with
 | inl j =>
  simp only [finSumFinEquiv_apply_left, Fin.addCases_left, Function.comp_apply,
    finSumFinEquiv_symm_apply_castAdd]
  simp [butterfly,dft,eval,evalAt,Matrix.mulVec,dotProduct,Matrix.one_apply,Matrix.diagonal_apply]
 | inr j =>
  simp only [finSumFinEquiv_apply_right, Fin.addCases_right, Function.comp_apply,
    finSumFinEquiv_symm_apply_natAdd]
  simp [butterfly,dft,eval,evalAt,Matrix.mulVec,dotProduct,Matrix.one_apply,Matrix.diagonal_apply, sub_eq_add_neg]

theorem dft_layers (k : ℕ) (ω : ℂ) (hω : IsPrimitiveRoot ω (2^k)) :
 Layered (dft (2^k) ω) (2*k) := by
 induction k generalizing ω with
 | zero =>
  change Layered (dft 1 ω) 0
  have he : dft 1 ω=(1 : Matrix (Fin 1) (Fin 1) ℂ) := by
   ext i j; fin_cases i; fin_cases j
   simp [dft]
  rw [he]
  exact Layered.identity
 | succ k ih =>
  have hs : IsPrimitiveRoot (ω^2) (2^k) :=
   IsPrimitiveRoot.pow (pow_pos (by decide) _) hω (by rw [pow_succ]; omega)
  have hh : ω^(2^k) = -1 :=
   (IsPrimitiveRoot.pow (pow_pos (by decide) _) hω (by rw [pow_succ])).eq_neg_one_of_two_right
  have hF := (ih (ω^2) hs).sum (ih (ω^2) hs)
  have hB := butterfly_layer (2^k) ω (hω.ne_zero (by positivity))
  have h := (hB.mul hF).two_reindex finSumFinEquiv (paritySumEquiv (2^k))
  rw [← dft_step (2^k) ω hh] at h
  have he : 2^(k+1)=2^k+2^k := by rw [pow_succ]; omega
  rw [he]
  simpa only [show 1+2*k+1=2*(k+1) by omega] using h
end ExactFourier.RadixTwo

end
end

section
noncomputable section
namespace ExactFourier.NewtonFourier
open scoped BigOperators
open Polynomial

theorem newton_succ (ω : ℂ) (k : ℕ) : newton ω (k+1)=newton ω k*(X-C (ω^k)) := by
 simp [newton,Finset.prod_range_succ]
theorem H_succ (ω : ℂ) (i : ℕ) : H ω (i+1)=H ω i*(1-ω^(i+1)) := by simp [H,Finset.prod_range_succ]
theorem scale_succ (ω : ℂ) (k : ℕ) : scale ω (k+1)=scale ω k*(-ω^k) := by simp [scale,Finset.prod_range_succ]

theorem newton_monic (ω : ℂ) (k : ℕ) : (newton ω k).Monic := monic_prod_X_sub_C _ _
@[simp] theorem newton_natDegree (ω : ℂ) (k : ℕ) : (newton ω k).natDegree=k := by
 induction k with
 | zero => simp
 | succ k ih => rw [newton_succ,natDegree_mul (newton_monic ω k).ne_zero (monic_X_sub_C _).ne_zero,ih,natDegree_X_sub_C]

theorem newton_eval_zero (ω : ℂ) (i k : ℕ) (h : i < k) : (newton ω k).eval (ω^i)=0 := by
 simp only [newton,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
 exact Finset.prod_eq_zero (Finset.mem_range.mpr h) (sub_self _)

theorem eval_factor (ω : ℂ) (i k : ℕ) (hki : k ≤ i) :
 (newton ω k).eval (ω^i)*H ω (i-k)=scale ω k*H ω i := by
 induction k with
 | zero => simp
 | succ k ih =>
  have hik : k ≤ i := by omega
  have hs : i-k=(i-(k+1))+1 := by omega
  have hpow : ω^i=ω^k*ω^(i-k) := by rw [← pow_add,Nat.add_sub_of_le hik]
  have hh := ih hik
  rw [hs,H_succ] at hh
  rw [newton_succ,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,scale_succ]
  rw [hpow,hs]
  rw [hpow,hs] at hh
  linear_combination (-ω^k)*hh

theorem H_ne_zero {ω : ℂ} {n : ℕ} (hω : IsPrimitiveRoot ω n) {i : ℕ} (hi : i < n) : H ω i ≠ 0 := by
 apply Finset.prod_ne_zero_iff.mpr
 intro j hj
 apply sub_ne_zero.mpr
 exact (hω.pow_ne_one_of_pos_of_lt (by omega : j+1 ≠ 0) (by have := Finset.mem_range.mp hj; omega)).symm

theorem scale_ne_zero {ω : ℂ} (hω : ω ≠ 0) (k : ℕ) : scale ω k ≠ 0 := by
 apply Finset.prod_ne_zero_iff.mpr
 intro j hj
 exact neg_ne_zero.mpr (pow_ne_zero j hω)

theorem N_lower (n : ℕ) (ω : ℂ) : (N n ω).IsLowerTriangular := by
 intro i j hij
 exact newton_eval_zero ω i.val j.val hij

theorem P_upper (n : ℕ) (ω : ℂ) : (P n ω).IsUpperTriangular := by
 intro i j hij
 exact coeff_eq_zero_of_natDegree_lt (by simpa using hij)

theorem dft_mul_P (n : ℕ) (ω : ℂ) : RadixTwo.dft n ω * P n ω=N n ω := by
 have hh := Matrix.eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials
  (fun i : Fin n=>ω^i.val) (fun k : Fin n=>newton ω k.val) (fun k=>by simp)
 have he : Matrix.vandermonde (fun i : Fin n=>ω^i.val)=RadixTwo.dft n ω := by
  ext i j; simp [Matrix.vandermonde,RadixTwo.dft,pow_mul]
 rw [he] at hh
 exact hh.symm
end ExactFourier.NewtonFourier

end
end

section
noncomputable section
namespace ExactFourier.Layered
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem inverse {M : Matrix α α ℂ} {d : ℕ} (h : Layered M d) : Layered M⁻¹ d := by
 induction h with
 | identity => simpa using (Layered.identity (α := _))
 | mono M hM => exact Layered.mono _ hM.inverse
 | pair M hM => exact Layered.pair _ (Matrix.isUnit_nonsing_inv_iff.mpr hM)
 | mul hM hN ihM ihN =>
  rw [Matrix.mul_inv_rev]
  simpa only [Nat.add_comm] using ihN.mul ihM
 | reindex f hM ih =>
  rw [MatrixSymmetry.inverse_reindex f _ hM.unit]
  exact ih.reindex f
 | sum hM hN ihM ihN =>
  rw [MatrixSymmetry.inverse_sum _ _ hM.unit hN.unit]
  exact ihM.sum ihN
 | weaken h hde ih => exact ih.weaken hde

theorem conjugate {M N : Matrix α α ℂ} {d e : ℕ} (hM : Layered M d) (hN : Layered N e) :
 Layered (M*N*M⁻¹) (2*d+e) := by
 simpa only [show d+e+d=2*d+e by omega] using (hM.mul hN).mul hM.inverse
end ExactFourier.Layered

end
end

section
noncomputable section
namespace ExactFourier.Layered
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
 [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem rect_diagonal (c : α→ℂ) : Layered (rectangularShear (Matrix.diagonal c)) 1 := by
 let M := fun i : α=>(!![1,c i;0,1] : Matrix (Fin 2) (Fin 2) ℂ)
 have hm : ∀ i,IsUnit (M i) := by
  intro i
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  change IsUnit ((!![1,c i;0,1] : Matrix (Fin 2) (Fin 2) ℂ).det)
  simp
 have h := (blockDiagonal M 1 (fun i=>Layered.pair (M i) (hm i))).reindex (twoProdEquiv α)
 have he : Matrix.reindex (twoProdEquiv α) (twoProdEquiv α) (Matrix.blockDiagonal M)=
  rectangularShear (Matrix.diagonal c) := by
  ext i j
  cases i <;> cases j <;>
   simp [twoProdEquiv,Matrix.reindex_apply,Matrix.blockDiagonal,M,rectangularShear,Matrix.one_apply,Matrix.diagonal_apply]
 rw [he] at h
 exact h

theorem rect_add {G H : Matrix α β ℂ} {d e : ℕ}
 (hG : Layered (rectangularShear G) d) (hH : Layered (rectangularShear H) e) :
 Layered (rectangularShear (G+H)) (d+e) := by
 rw [← rectangularShear_mul]
 exact hG.mul hH

theorem rect_neg {G : Matrix α β ℂ} {d : ℕ}
 (hG : Layered (rectangularShear G) d) : Layered (rectangularShear (-G)) d := by
 rw [← rectangularShear_inv]
 exact hG.inverse

theorem rect_mul_right {M : Matrix β β ℂ} {G : Matrix α β ℂ} {d e : ℕ}
 (hM : Layered M d) (hG : Layered (rectangularShear G) e) :
 Layered (rectangularShear (G*M)) (2*d+e) := by
 let := hM.unit.invertible
 have h := ((identity.weaken (Nat.zero_le d)).sum hM.inverse).conjugate hG
 have he : Matrix.fromBlocks (1 : Matrix α α ℂ) 0 0 M⁻¹ * rectangularShear G *
  (Matrix.fromBlocks (1 : Matrix α α ℂ) 0 0 M⁻¹)⁻¹=rectangularShear (G*M) := by
  rw [MatrixSymmetry.inverse_sum _ _ isUnit_one hM.inverse.unit,Matrix.inv_inv_of_invertible]
  simp [rectangularShear,Matrix.fromBlocks_multiply,Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hM.unit)]
 rw [he] at h
 exact h
end ExactFourier.Layered

end
end

section
noncomputable section
namespace ExactFourier.Layered
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
 [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem rect_first
    {α : Type} {β : Type} {γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ] (G : Matrix α β ℂ) :
 Matrix.reindex (Equiv.sumAssoc α β γ) (Equiv.sumAssoc α β γ)
  (Matrix.fromBlocks (rectangularShear G) 0 0 (1 : Matrix γ γ ℂ)) =
 rectangularShear (Matrix.fromCols G (0 : Matrix α γ ℂ)) := by
 ext i j
 rcases i with i|(i|i) <;> rcases j with j|(j|j) <;>
  simp [rectangularShear,Matrix.reindex_apply,Matrix.one_apply]

theorem rect_last
    {α : Type} {β : Type} {γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ] (G : Matrix α γ ℂ) :
 Matrix.reindex (swapLast (α := α) (β := β) (γ := γ)) (swapLast (α := α) (β := β) (γ := γ))
  (Matrix.fromBlocks (rectangularShear G) 0 0 (1 : Matrix β β ℂ)) =
 rectangularShear (Matrix.fromCols (0 : Matrix α β ℂ) G) := by
 ext i j
 rcases i with i|(i|i) <;> rcases j with j|(j|j) <;>
  simp [rectangularShear,Matrix.reindex_apply,Matrix.one_apply,swapLast]

theorem commutator_identity (G : Matrix α β ℂ) (H : Matrix β γ ℂ) :
 rectangularShear (Matrix.fromCols G (0 : Matrix α γ ℂ)) *
 Matrix.fromBlocks (1 : Matrix α α ℂ) 0 0 (rectangularShear H) *
 rectangularShear (Matrix.fromCols (-G) (0 : Matrix α γ ℂ)) *
 Matrix.fromBlocks (1 : Matrix α α ℂ) 0 0 (rectangularShear (-H)) =
 rectangularShear (Matrix.fromCols (0 : Matrix α β ℂ) (G*H)) := by
 simp only [rectangularShear,Matrix.fromBlocks_multiply,Matrix.mul_one,Matrix.one_mul,
  Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add]
 ext i j
 rcases i with i|(i|i) <;> rcases j with j|(j|j) <;>
  simp [Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply,Finset.sum_add_distrib,
    Finset.sum_neg_distrib,add_mul]

theorem rect_product_stable {G : Matrix α β ℂ} {H : Matrix β γ ℂ} {d e : ℕ}
 (hG : Layered (rectangularShear G) d) (hH : Layered (rectangularShear H) e) :
 Layered (Matrix.fromBlocks (rectangularShear (G*H)) 0 0 (1 : Matrix β β ℂ)) (2*(d+e)) := by
 have hu := (hG.sum (identity.weaken (Nat.zero_le d))).reindex (Equiv.sumAssoc α β γ)
 rw [rect_first] at hu
 have hun := (hG.rect_neg.sum (identity.weaken (Nat.zero_le d))).reindex (Equiv.sumAssoc α β γ)
 rw [rect_first] at hun
 have hv := (identity.weaken (Nat.zero_le e) (α := α)).sum hH
 have hvn := (identity.weaken (Nat.zero_le e) (α := α)).sum hH.rect_neg
 have ht := ((hu.mul hv).mul hun).mul hvn
 rw [commutator_identity,←rect_last] at ht
 have hs := ht.reindex (swapLast (α := α) (β := β) (γ := γ)).symm
 simpa only [reindex_inverse,
  show d+e+d+e=2*(d+e) by omega] using hs
end ExactFourier.Layered

end
end

section
noncomputable section
namespace ExactFourier.Layered
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
 [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem rect_transpose {G : Matrix α β ℂ} {d : ℕ}
 (hG : Layered (rectangularShear G) d) : Layered (rectangularShear G.transpose) d := by
 have h := hG.transpose.reindex (Equiv.sumComm α β)
 have he : Matrix.reindex (Equiv.sumComm α β) (Equiv.sumComm α β)
  (rectangularShear G).transpose=rectangularShear G.transpose := by
  ext i j
  cases i <;> cases j <;> simp [rectangularShear,Matrix.reindex_apply,Matrix.one_apply,eq_comm]
 rw [he] at h
 exact h

theorem embedded_injection (e : β↪α) :
 Embedded.matrix (e.sumMap (Function.Embedding.refl β))
 (rectangularShear (1 : Matrix β β ℂ)) =
 rectangularShear ((1 : Matrix α α ℂ).submatrix id e) := by
 classical
 let f := e.sumMap (Function.Embedding.refl β)
 have ho (i : α) (hi : i∉Set.range e) : (Sum.inl i : α⊕β)∉Set.range f := by
  rintro ⟨a,h⟩; cases a with
  | inl a => exact hi ⟨a,Sum.inl.inj h⟩
  | inr a => cases h
 ext i j
 rcases i with i|i <;> rcases j with j|j
 · by_cases hi : i∈Set.range e
   · obtain ⟨i,rfl⟩ := hi
     by_cases hj : j∈Set.range e
     · obtain ⟨j,rfl⟩ := hj
       change Embedded.matrix f _ (f (.inl i)) (f (.inl j))=_
       rw [Embedded.matrix_on]
       simp [rectangularShear,Matrix.one_apply,e.injective.eq_iff]
     · rw [Embedded.matrix_off_col f _ _ _ (ho j hj)]
       simp [rectangularShear,Matrix.one_apply]
   · rw [Embedded.matrix_off_row f _ _ _ (ho i hi)]
     simp [rectangularShear,Matrix.one_apply]
 · by_cases hi : i∈Set.range e
   · obtain ⟨i,rfl⟩ := hi
     change Embedded.matrix f _ (f (.inl i)) (f (.inr j))=_
     rw [Embedded.matrix_on]
     simp [rectangularShear,Matrix.one_apply,e.injective.eq_iff]
   · rw [Embedded.matrix_off_row f _ _ _ (ho i hi)]
     have hn : i≠e j := fun h=>hi ⟨j,h.symm⟩
     simp [rectangularShear,hn]
 · by_cases hj : j∈Set.range e
   · obtain ⟨j,rfl⟩ := hj
     change Embedded.matrix f _ (f (.inr i)) (f (.inl j))=_
     rw [Embedded.matrix_on]
     simp [rectangularShear]
   · rw [Embedded.matrix_off_col f _ _ _ (ho j hj)]
     simp [rectangularShear]
 · change Embedded.matrix f _ (f (.inr i)) (f (.inr j))=_
   rw [Embedded.matrix_on]
   simp [rectangularShear]

theorem rect_injection (e : β↪α) : Layered (rectangularShear ((1 : Matrix α α ℂ).submatrix id e)) 1 := by
 rw [← embedded_injection e]
 have h := rect_diagonal (fun _ : β=>(1 : ℂ))
 rw [Matrix.diagonal_one] at h
 exact h.embed _

theorem rect_projection (e : β↪α) : Layered (rectangularShear ((1 : Matrix α α ℂ).submatrix e id)) 1 := by
 simpa [Matrix.transpose_submatrix] using (rect_injection e).rect_transpose

theorem rect_submatrix_stable {M : Matrix γ γ ℂ} {d : ℕ}
 (hM : Layered M d) (e : α↪γ) (f : β↪γ) :
 Layered (Matrix.fromBlocks (rectangularShear (M.submatrix e f)) 0 0 (1 : Matrix γ γ ℂ)) (4*d+4) := by
 have hG := hM.rect_mul_right (rect_projection e)
 have h := hG.rect_product_stable (rect_injection f)
 have he : ((1 : Matrix γ γ ℂ).submatrix e id * M) * (1 : Matrix γ γ ℂ).submatrix id f=M.submatrix e f := by
  ext i j
  simp [Matrix.mul_apply,Matrix.one_apply]
 rw [he] at h
 simpa only [show 2*(2*d+1+1)=4*d+4 by omega] using h
end ExactFourier.Layered

end
end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.RectStableAlgebra
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
noncomputable section
namespace ExactFourier.Layered
variable {α β γ σ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype σ]
 [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq σ]

theorem stable_rect_add {G H : Matrix α β ℂ} {d e : ℕ}
 (hG : Layered (Matrix.fromBlocks (rectangularShear G) 0 0 (1 : Matrix σ σ ℂ)) d)
 (hH : Layered (Matrix.fromBlocks (rectangularShear H) 0 0 (1 : Matrix σ σ ℂ)) e) :
 Layered (Matrix.fromBlocks (rectangularShear (G+H)) 0 0 (1 : Matrix σ σ ℂ)) (d+e) := by
 have h := hG.mul hH
 simpa [Matrix.fromBlocks_multiply,rectangularShear_mul] using h

theorem stable_rect_transpose {G : Matrix α β ℂ} {d : ℕ}
 (hG : Layered (Matrix.fromBlocks (rectangularShear G) 0 0 (1 : Matrix σ σ ℂ)) d) :
 Layered (Matrix.fromBlocks (rectangularShear G.transpose) 0 0 (1 : Matrix σ σ ℂ)) d := by
 have h := hG.transpose.reindex ((Equiv.sumComm α β).sumCongr (Equiv.refl σ))
 have he : Matrix.reindex ((Equiv.sumComm α β).sumCongr (Equiv.refl σ))
   ((Equiv.sumComm α β).sumCongr (Equiv.refl σ))
   (Matrix.fromBlocks (rectangularShear G) 0 0 (1 : Matrix σ σ ℂ)).transpose=
   Matrix.fromBlocks (rectangularShear G.transpose) 0 0 (1 : Matrix σ σ ℂ) := by
  ext i j
  rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
    simp [rectangularShear,Matrix.reindex_apply,Matrix.one_apply,eq_comm]
 rw [he] at h
 exact h

theorem split_rows_left_matrix
    {α : Type} {β : Type} {γ : Type} {σ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype σ] [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq σ] (G : Matrix α γ ℂ) :
 Matrix.reindex (splitRowsLeft (β := β) (σ := σ)) (splitRowsLeft (β := β) (σ := σ))
  (Matrix.fromBlocks (rectangularShear G) 0 0 (1 : Matrix (β⊕σ) (β⊕σ) ℂ))=
 Matrix.fromBlocks (rectangularShear (Matrix.fromRows G (0 : Matrix β γ ℂ))) 0 0 (1 : Matrix σ σ ℂ) := by
 ext i j
 rcases i with ((i|i)|i)|i <;> rcases j with ((j|j)|j)|j <;>
  simp [rectangularShear,Matrix.reindex_apply,Matrix.one_apply,splitRowsLeft]

theorem split_rows_right_matrix
    {α : Type} {β : Type} {γ : Type} {σ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype σ] [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq σ] (H : Matrix β γ ℂ) :
 Matrix.reindex (splitRowsRight (α := α) (σ := σ)) (splitRowsRight (α := α) (σ := σ))
  (Matrix.fromBlocks (rectangularShear H) 0 0 (1 : Matrix (α⊕σ) (α⊕σ) ℂ))=
 Matrix.fromBlocks (rectangularShear (Matrix.fromRows (0 : Matrix α γ ℂ) H)) 0 0 (1 : Matrix σ σ ℂ) := by
 ext i j
 rcases i with ((i|i)|i)|i <;> rcases j with ((j|j)|j)|j <;>
  simp [rectangularShear,Matrix.reindex_apply,Matrix.one_apply,splitRowsLeft,splitRowsRight]

theorem stable_rect_split_rows {G : Matrix α γ ℂ} {H : Matrix β γ ℂ} {d e : ℕ}
 (hG : Layered (Matrix.fromBlocks (rectangularShear G) 0 0 (1 : Matrix (β⊕σ) (β⊕σ) ℂ)) d)
 (hH : Layered (Matrix.fromBlocks (rectangularShear H) 0 0 (1 : Matrix (α⊕σ) (α⊕σ) ℂ)) e) :
 Layered (Matrix.fromBlocks (rectangularShear (Matrix.fromRows G H)) 0 0 (1 : Matrix σ σ ℂ)) (d+e) := by
 have h1 := hG.reindex (splitRowsLeft (β := β) (σ := σ))
 have h2 := hH.reindex (splitRowsRight (α := α) (σ := σ))
 rw [split_rows_left_matrix] at h1
 rw [split_rows_right_matrix] at h2
 have h := h1.stable_rect_add h2
 have he : Matrix.fromRows G (0 : Matrix β γ ℂ)+Matrix.fromRows (0 : Matrix α γ ℂ) H=
  Matrix.fromRows G H := by ext i j; cases i <;> simp
 rw [he] at h
 exact h
end ExactFourier.Layered

end
end

section
noncomputable section
namespace ExactFourier.Layered
variable {α β σ τ α' β' σ' : Type} [Fintype α] [Fintype β] [Fintype σ] [Fintype τ]
 [Fintype α'] [Fintype β'] [Fintype σ']
 [DecidableEq α] [DecidableEq β] [DecidableEq σ] [DecidableEq τ]
 [DecidableEq α'] [DecidableEq β'] [DecidableEq σ']

theorem stable_reindex {G : Matrix α β ℂ} {d : ℕ}
 (h : Layered (Matrix.fromBlocks (rectangularShear G) 0 0 (1 : Matrix σ σ ℂ)) d)
 (e : α≃α') (f : β≃β') (g : σ≃σ') :
 Layered (Matrix.fromBlocks (rectangularShear (Matrix.reindex e f G)) 0 0 (1 : Matrix σ' σ' ℂ)) d := by
 have hh := h.reindex ((e.sumCongr f).sumCongr g)
 have he : Matrix.reindex ((e.sumCongr f).sumCongr g) ((e.sumCongr f).sumCongr g)
  (Matrix.fromBlocks (rectangularShear G) 0 0 (1 : Matrix σ σ ℂ))=
  Matrix.fromBlocks (rectangularShear (Matrix.reindex e f G)) 0 0 (1 : Matrix σ' σ' ℂ) := by
  ext i j
  rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
   simp [rectangularShear,Matrix.reindex_apply,Matrix.one_apply]
 rw [he] at hh
 exact hh

theorem stable_extra {G : Matrix α β ℂ} {d : ℕ}
 (h : Layered (Matrix.fromBlocks (rectangularShear G) 0 0 (1 : Matrix σ σ ℂ)) d) :
 Layered (Matrix.fromBlocks (rectangularShear G) 0 0 (1 : Matrix (σ⊕τ) (σ⊕τ) ℂ)) d := by
 have hh := (h.sum (identity.weaken (Nat.zero_le d))).reindex (Equiv.sumAssoc (α⊕β) σ τ)
 have he : Matrix.reindex (Equiv.sumAssoc (α⊕β) σ τ) (Equiv.sumAssoc (α⊕β) σ τ)
  (Matrix.fromBlocks (Matrix.fromBlocks (rectangularShear G) 0 0 (1 : Matrix σ σ ℂ)) 0 0
   (1 : Matrix τ τ ℂ))=Matrix.fromBlocks (rectangularShear G) 0 0 (1 : Matrix (σ⊕τ) (σ⊕τ) ℂ) := by
  ext i j
  rcases i with i|i|i <;> rcases j with j|j|j <;>
   simp [Matrix.reindex_apply,Matrix.one_apply]
 rw [he] at hh
 exact hh

theorem stable_scratch_mono {G : Matrix α β ℂ} {d s t : ℕ}
 (h : Layered (Matrix.fromBlocks (rectangularShear G) 0 0 (1 : Matrix (Fin s) (Fin s) ℂ)) d)
 (hst : s≤t) :
 Layered (Matrix.fromBlocks (rectangularShear G) 0 0 (1 : Matrix (Fin t) (Fin t) ℂ)) d := by
 have hh := (h.stable_extra (τ := Fin (t-s))).stable_reindex (Equiv.refl α) (Equiv.refl β)
  (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hst)))
 simpa using hh

theorem stable_zero {G : Matrix α β ℂ} {d : ℕ}
 (h : Layered (Matrix.fromBlocks (rectangularShear G) 0 0 (1 : Matrix (Fin 0) (Fin 0) ℂ)) d) :
 Layered (rectangularShear G) d := by
 have hh := h.reindex (Equiv.sumEmpty (α⊕β) (Fin 0))
 have he : Matrix.reindex (Equiv.sumEmpty (α⊕β) (Fin 0)) (Equiv.sumEmpty (α⊕β) (Fin 0))
  (Matrix.fromBlocks (rectangularShear G) 0 0 (1 : Matrix (Fin 0) (Fin 0) ℂ))=rectangularShear G := by
  ext i j; rfl
 rw [he] at hh
 exact hh

theorem stable_empty_rows (G : Matrix (Fin 0) β ℂ) (d : ℕ) :
 Layered (Matrix.fromBlocks (rectangularShear G) 0 0 (1 : Matrix σ σ ℂ)) d := by
 have he : Matrix.fromBlocks (rectangularShear G) 0 0 (1 : Matrix σ σ ℂ)=1 := by
  ext i j
  rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
    simp [rectangularShear,Matrix.one_apply] ; exact Fin.elim0 ‹Fin 0›
 rw [he]
 exact identity.weaken (Nat.zero_le d)

theorem stable_empty_cols (G : Matrix α (Fin 0) ℂ) (d : ℕ) :
 Layered (Matrix.fromBlocks (rectangularShear G) 0 0 (1 : Matrix σ σ ℂ)) d := by
 exact (stable_empty_rows G.transpose d (σ := σ)).stable_rect_transpose

theorem stable_rows_nat {a b e s d f : ℕ} (M : ℕ→ℕ→ℂ)
 (hG : Layered (Matrix.fromBlocks (rectangularShear (fun i : Fin a=>fun j : Fin e=>M i.val j.val))
  0 0 (1 : Matrix (Fin (b+s)) (Fin (b+s)) ℂ)) d)
 (hH : Layered (Matrix.fromBlocks (rectangularShear (fun i : Fin b=>fun j : Fin e=>M (a+i.val) j.val))
  0 0 (1 : Matrix (Fin (a+s)) (Fin (a+s)) ℂ)) f) :
 Layered (Matrix.fromBlocks (rectangularShear (fun i : Fin (a+b)=>fun j : Fin e=>M i.val j.val))
  0 0 (1 : Matrix (Fin s) (Fin s) ℂ)) (d+f) := by
 have h1 := hG.stable_reindex (Equiv.refl _) (Equiv.refl _) finSumFinEquiv.symm
 have h2 := hH.stable_reindex (Equiv.refl _) (Equiv.refl _) finSumFinEquiv.symm
 change Layered (Matrix.fromBlocks (rectangularShear (fun i : Fin a=>fun j : Fin e=>M i.val j.val))
  0 0 (1 : Matrix (Fin b⊕Fin s) (Fin b⊕Fin s) ℂ)) d at h1
 change Layered (Matrix.fromBlocks (rectangularShear (fun i : Fin b=>fun j : Fin e=>M (a+i.val) j.val))
  0 0 (1 : Matrix (Fin a⊕Fin s) (Fin a⊕Fin s) ℂ)) f at h2
 have hh := (h1.stable_rect_split_rows h2).stable_reindex finSumFinEquiv (Equiv.refl _) (Equiv.refl _)
 have he : Matrix.reindex finSumFinEquiv (Equiv.refl (Fin e))
  (Matrix.fromRows (fun i : Fin a=>fun j : Fin e=>M i.val j.val)
   (fun i : Fin b=>fun j : Fin e=>M (a+i.val) j.val))=
  (fun i : Fin (a+b)=>fun j : Fin e=>M i.val j.val) := by
  ext i j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  cases i <;> simp [Matrix.reindex_apply,Matrix.fromRows]
 rw [he] at hh
 exact hh
end ExactFourier.Layered

end
end

section
noncomputable section
namespace ExactFourier
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
 [DecidableEq α] [DecidableEq β] [DecidableEq γ]

namespace SumLayered
 theorem single {M : Matrix α α ℂ} {d : ℕ} (h : Layered M d) : SumLayered M d 1 := by
  exact ⟨[M],by simp,by simp,by simpa⟩
 theorem weaken {M : Matrix α α ℂ} {d e c f : ℕ} (h : SumLayered M d c)
  (hde : d≤e) (hcf : c≤f) : SumLayered M e f := by
  obtain ⟨L,hL,he,hd⟩ := h
  exact ⟨L,hL.trans hcf,he,fun N hn=>(hd N hn).weaken hde⟩
 theorem add {M N : Matrix α α ℂ} {d c e : ℕ} (hM : SumLayered M d c) (hN : SumLayered N d e) :
  SumLayered (M+N) d (c+e) := by
  obtain ⟨L,hL,rfl,hd⟩ := hM
  obtain ⟨K,hK,rfl,he⟩ := hN
  refine ⟨L++K, ?_,by simp,?_⟩
  · simpa only [List.length_append] using Nat.add_le_add hL hK
  · intro M h; rcases List.mem_append.mp h with h|h
    · exact hd M h
    · exact he M h
 theorem transpose {M : Matrix α α ℂ} {d c : ℕ} (hM : SumLayered M d c) :
  SumLayered M.transpose d c := by
  obtain ⟨L,hL,rfl,hd⟩ := hM
  refine ⟨L.map Matrix.transpose,by simpa using hL,?_,?_⟩
  · clear hL hd
    induction L with
    | nil => simp
    | cons A L ih => simp [ih,Matrix.transpose_add]
  · intro M h; obtain ⟨N,hN,rfl⟩:=List.mem_map.mp h
    exact (hd N hN).transpose
 theorem mul {M N : Matrix α α ℂ} {d e c f : ℕ} (hM : SumLayered M d c) (hN : SumLayered N e f) :
  SumLayered (M*N) (d+e) (c*f) := by
  obtain ⟨L,hL,rfl,hd⟩ := hM
  obtain ⟨K,hK,rfl,he⟩ := hN
  let P := L.flatMap (fun A=>K.map (fun B=>A*B))
  have hlen : P.length=L.length*K.length := by
   dsimp [P]; induction L with
   | nil => simp
   | cons A L ih => simp [Nat.add_mul,Nat.add_comm]
  refine ⟨P,hlen.le.trans (Nat.mul_le_mul hL hK),?_,?_⟩
  · dsimp [P]
    clear hL hd hlen P hK he
    have hm (A : Matrix α α ℂ) : (K.map (fun B=>A*B)).sum=A*K.sum := by
     induction K with
     | nil => simp
     | cons B K ih => simp_all [mul_add]
    induction L with
    | nil => simp
    | cons A L ih => simp [ih,hm,add_mul]
  · intro M h
    obtain ⟨A,hA,h⟩:=List.mem_flatMap.mp h
    obtain ⟨B,hB,rfl⟩:=List.mem_map.mp h
    exact (hd A hA).mul (he B hB)

 theorem diagonal (c : α→ℂ) : SumLayered (Matrix.diagonal c) 1 2 := by
  classical
  obtain ⟨lam,hlam⟩ := Infinite.exists_notMem_finset (insert 0 (Finset.univ.image c))
  simp only [Finset.mem_insert,not_or] at hlam
  have h0 : lam≠0 := hlam.1
  have hc : ∀ i,c i-lam≠0 := by
   intro i h; apply hlam.2
   exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,sub_eq_zero.mp h⟩
  let A := Matrix.diagonal (fun i=>c i-lam)
  let B := Matrix.diagonal (fun _ : α=>lam)
  have he : A+B=Matrix.diagonal c := by ext i j; by_cases h : i=j <;> simp [A,B,h]
  rw [←he]
  exact (single (Layered.mono A (MonomialMatrix.diagonal _ hc))).add
    (single (Layered.mono B (MonomialMatrix.diagonal _ (fun _=>h0))))

 theorem submatrix_stable {M : Matrix γ γ ℂ} {d c : ℕ} (hM : SumLayered M d c)
  (e : α↪γ) (f : β↪γ) :
  Layered (Matrix.fromBlocks (rectangularShear (M.submatrix e f)) 0 0 (1 : Matrix γ γ ℂ)) (c*(4*d+4)) := by
  obtain ⟨L,hL,rfl,hd⟩:=hM
  have hh : ∀ L : List (Matrix γ γ ℂ), (∀ M∈L,Layered M d) →
   Layered (Matrix.fromBlocks (rectangularShear (L.sum.submatrix e f)) 0 0 (1 : Matrix γ γ ℂ)) (L.length*(4*d+4)) := by
   intro L h
   induction L with
   | nil =>
    simpa [rectangularShear] using (Layered.identity (α := (α⊕β)⊕γ))
   | cons M L ih =>
    have hM := (h M (by simp)).rect_submatrix_stable e f
    have hL := ih (fun N hn=>h N (by simp [hn]))
    have ht := hM.mul hL
    have he : Matrix.fromBlocks (rectangularShear (M.submatrix e f)) 0 0 (1 : Matrix γ γ ℂ) *
      Matrix.fromBlocks (rectangularShear (L.sum.submatrix e f)) 0 0 (1 : Matrix γ γ ℂ)=
      Matrix.fromBlocks (rectangularShear ((M+L.sum).submatrix e f)) 0 0 (1 : Matrix γ γ ℂ) := by
     simp [Matrix.fromBlocks_multiply,rectangularShear_mul,Matrix.submatrix_add]
    rw [he] at ht
    simpa [Nat.add_mul,Nat.add_comm] using ht
  exact (hh L hd).weaken (Nat.mul_le_mul_right _ hL)
end SumLayered
end ExactFourier

end
end

section
noncomputable section
namespace ExactFourier.RadixTwo
open Polynomial
open scoped BigOperators

theorem convolution_sumLayered (k : ℕ) (f : ℂ[X]) : SumLayered (convolutionMatrix k f) (4*k+1) 2 := by
 have hω : IsPrimitiveRoot (zeta (2^k)) (2^k) := Complex.isPrimitiveRoot_exp _ (by positivity)
 have h := ((SumLayered.single (dft_layers k _ hω.inv)).mul
  (SumLayered.diagonal (fun i : Fin (2^k)=>((2^k : ℕ) : ℂ)⁻¹*f.eval ((zeta (2^k))^i.val)))).mul
  (SumLayered.single (dft_layers k _ hω))
 simpa only [convolutionMatrix,show 2*k+1+2*k=4*k+1 by omega, Nat.one_mul,Nat.mul_one] using h

theorem convolution_mulVec (k : ℕ) (f : ℂ[X]) (x : Fin (2^k)→ℂ)
 (hx : (f*Polynomial.ofFn (2^k) x).natDegree < 2^k) :
 (convolutionMatrix k f).mulVec x =fun i=>(f*Polynomial.ofFn (2^k) x).coeff i.val := by
 have hω : IsPrimitiveRoot (zeta (2^k)) (2^k) := Complex.isPrimitiveRoot_exp _ (by positivity)
 have h := convolution_formula (by positivity : 0 < 2^k) _ hω f (Polynomial.ofFn (2^k) x) hx
 change eval (2^k) (zeta (2^k))⁻¹ _ = _ at h
 dsimp only [convolutionMatrix]
 rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec]
 change eval (2^k) (zeta (2^k))⁻¹ _=_
 rw [←h]
 congr 1
 funext i
 rw [Matrix.mulVec_diagonal]
 change _*eval (2^k) (zeta (2^k)) x i=_
 rw [eval_ofFn]

theorem ofFn_single {n : ℕ} (j : Fin n) :
 Polynomial.ofFn n (Pi.single j (1 : ℂ))=Polynomial.monomial j.val 1 := by
 ext i
 by_cases hi : i < n
 · rw [Polynomial.ofFn_coeff_eq_val_of_lt _ hi]
   simp [Polynomial.coeff_monomial,Pi.single_apply,Fin.ext_iff,eq_comm]
 · rw [Polynomial.ofFn_coeff_eq_zero_of_ge _ (by omega)]
   have hn : j.val≠i := by have := j.isLt; omega
   simp [Polynomial.coeff_monomial,hn]

theorem convolution_entry (k : ℕ) (f : ℂ[X]) (i j : Fin (2^k))
 (hj : f.natDegree+j.val < 2^k) :
 convolutionMatrix k f i j=if j.val ≤ i.val then f.coeff (i.val-j.val) else 0 := by
 have hx : (f*Polynomial.ofFn (2^k) (Pi.single j (1 : ℂ))).natDegree < 2^k := by
  rw [ofFn_single]
  exact (Polynomial.natDegree_mul_le.trans (Nat.add_le_add_left (Polynomial.natDegree_monomial_le (1 : ℂ)) _)).trans_lt hj
 have h := congrFun (convolution_mulVec k f (Pi.single j 1) hx) i
 rw [Matrix.mulVec_single_one,ofFn_single] at h
 change convolutionMatrix k f i j = _ at h
 rw [h]
 rw [Polynomial.monomial_one_right_eq_X_pow,Polynomial.coeff_mul_X_pow']
end ExactFourier.RadixTwo

end
end

section
noncomputable section
namespace ExactFourier
open scoped BigOperators

theorem sum_initial {a n : ℕ} (h : a≤n) (f : Fin n→ℂ) :
 (∑i : Fin n,if i.val<a then f i else 0)=∑i : Fin a,f (initialEmbedding h i) := by
 classical
 let e:=initialEmbedding h
 have hi : Function.Injective e:=e.injective
 have hr : ∀ j : Fin n,j∈Finset.univ.image e ↔ j.val<a := by
  intro j
  constructor
  · intro hj; obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hj; exact i.isLt
  · intro hj; exact Finset.mem_image.mpr ⟨⟨j.val,hj⟩,Finset.mem_univ _,rfl⟩
 rw [←Finset.sum_image (fun i _ j _ he=>hi he)]
 rw [←Finset.sum_subset (Finset.subset_univ (Finset.univ.image e))]
 · apply Finset.sum_congr rfl
   intro j hj
   rw [ite_eq_left ((hr j).mp hj)]
 · intro j hj hn
   rw [ite_eq_right (mt ((hr j).mpr) hn)]

theorem compress_product {a b e n : ℕ} (ha : a≤n) (hb : b≤n) (he : e≤n)
 (M N : Matrix (Fin n) (Fin n) ℂ) :
 (M * Matrix.diagonal (fun i : Fin n=>if i.val<e then (1 : ℂ) else 0) * N).submatrix
  (initialEmbedding ha) (initialEmbedding hb)=
 (M.submatrix (initialEmbedding ha) (initialEmbedding he)) *
 (N.submatrix (initialEmbedding he) (initialEmbedding hb)) := by
 ext i j
 rw [Matrix.submatrix_apply,Matrix.mul_apply]
 simp only [Matrix.mul_diagonal]
 have h := sum_initial he (fun l=>M (initialEmbedding ha i) l*N l (initialEmbedding hb j))
 simpa [Matrix.mul_apply,Matrix.submatrix_apply,ite_mul,mul_ite] using h
end ExactFourier

end
end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.DisplacementKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
noncomputable section
namespace ExactFourier.Displacement
open scoped BigOperators

theorem kernel_succ (v w : ℕ→ℂ) (i j : ℕ) :
 kernel v w (i+1) (j+1)=v (i+1)*w (j+1)+kernel v w i j := by
 rw [kernel,show min (i+1) (j+1)+1=(min i j+1)+1 by omega,Finset.sum_range_succ']
 simp only [Nat.add_sub_add_right,Nat.sub_zero]
 rw [kernel,add_comm]

theorem kernel_eq_mul (v w : ℕ→ℂ) (a e : ℕ) :
 (fun i : Fin a=>fun j : Fin e=>kernel v w i.val j.val)=lower v a e*(lower w e e).transpose := by
 ext i j
 rw [Matrix.mul_apply]
 simp only [lower,Matrix.transpose_apply]
 rw [Fin.sum_univ_eq_sum_range (fun l=>(if l ≤ i.val then v (i.val-l) else 0)*(if l ≤ j.val then w (j.val-l) else 0))]
 have hs : min i.val j.val+1 ≤ e := by have := j.isLt; omega
 have he : (∑l∈Finset.range e, (if l ≤ i.val then v (i.val-l) else 0)*(if l ≤ j.val then w (j.val-l) else 0))=
  ∑l∈Finset.range (min i.val j.val+1),v (i.val-l)*w (j.val-l) := by
  rw [←Finset.sum_subset (Finset.range_mono hs)]
  · apply Finset.sum_congr rfl
    intro l hl
    have hl' := Finset.mem_range.mp hl
    simp [show l ≤ i.val by omega,show l ≤ j.val by omega]
  · intro l hl hn
    have hn' : ¬l < min i.val j.val+1 := fun hh=>hn (Finset.mem_range.mpr hh)
    by_cases hi : l ≤ i.val
    · simp [hi,show ¬l ≤ j.val by omega]
    · simp [hi]
 simpa [lower,kernel,Matrix.transpose_apply] using he.symm

/-- The exact rank-three displacement reconstruction, with only the stated
interior outer-product recurrence; no analytic or generic-position premise. -/
theorem reconstruct (a e : ℕ) (ha : 0 < a) (he : 0 < e) (M : ℕ→ℕ→ℂ) (v w : ℕ→ℂ)
 (hrec : ∀ i j, i+1 < a → j+1 < e → M (i+1) (j+1)=M i j+v (i+1)*w (j+1)) :
 let row := fun j=>M 0 j-v 0*w j
 let col := fun i=>if i=0 then 0 else M i 0-v i*w 0
 ∀ i j, i < a → j < e → M i j=kernel v w i j+kernel delta row i j+kernel col delta i j := by
 obtain ⟨rows, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
 obtain ⟨columns, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt he)
 dsimp only
 intro i
 induction i with
 | zero =>
  intro j hi hj
  simp [delta]
 | succ i ih =>
  intro j hi hj
  cases j with
  | zero => simp [delta]
  | succ j =>
   rw [hrec i j hi hj,kernel_succ,kernel_succ,kernel_succ,ih j (by omega) (by omega)]
   simp only [delta,show i+1≠0 by omega,show j+1≠0 by omega,ite_false,zero_mul,mul_zero,zero_add]
   ring
end ExactFourier.Displacement

end
end

section
noncomputable section
namespace ExactFourier.Displacement
open Polynomial RadixTwo

theorem coeff_ofFn_extend (a : ℕ) (v : Fin a→ℂ) : (Polynomial.ofFn a v).coeff=extendVector v := by
 funext i
 by_cases hi : i < a
 · simp [Polynomial.ofFn_coeff_eq_val_of_lt _ hi,extendVector,hi]
 · simp [Polynomial.ofFn_coeff_eq_zero_of_ge _ (by omega : a ≤ i),extendVector,hi]

theorem convolution_submatrix (a e k : ℕ) (ha : 0 < a) (h : a+e ≤ 2^k) (haL : a ≤ 2^k) (heL : e ≤ 2^k)
 (v : Fin a→ℂ) :
 (convolutionMatrix k (Polynomial.ofFn a v)).submatrix (initialEmbedding haL) (initialEmbedding heL)=lower (extendVector v) a e := by
 ext i j
 dsimp only [Matrix.submatrix_apply,lower]
 rw [convolution_entry]
 · rw [coeff_ofFn_extend]
   rfl
 · have hdeg:=Polynomial.ofFn_natDegree_lt (by omega : 1 ≤ a) v
   have hj:=j.isLt
   change (Polynomial.ofFn a v).natDegree+j.val < 2^k
   omega

theorem fullKernel_sumLayered (k a e : ℕ) (v : Fin a→ℂ) (w : Fin e→ℂ) :
 SumLayered (fullKernel k a e v w) (8*k+3) 8 := by
 have h := ((convolution_sumLayered k (Polynomial.ofFn a v)).mul
  (SumLayered.diagonal (fun i : Fin (2^k)=>if i.val < e then 1 else 0))).mul
  (convolution_sumLayered k (Polynomial.ofFn e w)).transpose
 simpa only [fullKernel,show 4*k+1+1+(4*k+1)=8*k+3 by omega,show 2*2*2=8 by decide] using h

theorem kernel_submatrix (a e k : ℕ) (ha : 0 < a) (he : 0 < e) (h : 2*(a+e) ≤ 2^k)
 (v : Fin a→ℂ) (w : Fin e→ℂ) :
 (fullKernel k a e v w).submatrix (initialEmbedding (by omega : a ≤ 2^k)) (initialEmbedding (by omega : e ≤ 2^k))=
 (fun i : Fin a=>fun j : Fin e=>kernel (extendVector v) (extendVector w) i.val j.val) := by
 rw [kernel_eq_mul,fullKernel,compress_product (by omega) (by omega) (by omega : e ≤ 2^k)]
 rw [convolution_submatrix a e k ha (by omega) (by omega) (by omega)]
 have heq : ((convolutionMatrix k (Polynomial.ofFn e w)).transpose).submatrix
    (initialEmbedding (by omega : e ≤ 2^k)) (initialEmbedding (by omega : e ≤ 2^k))=
    (lower (extendVector w) e e).transpose := by
  rw [←Matrix.transpose_submatrix]
  rw [convolution_submatrix e e k he (by omega) (by omega) (by omega)]
 rw [heq]

end ExactFourier.Displacement

end
end

section
noncomputable section
namespace ExactFourier.Displacement

theorem kernel_congr (v v' w w' : ℕ→ℂ) (i j : ℕ)
 (hv : ∀ l, l ≤ i → v l=v' l) (hw : ∀ l, l ≤ j → w l=w' l) : kernel v w i j=kernel v' w' i j := by
 apply Finset.sum_congr rfl
 intro l hl
 rw [hv _ (Nat.sub_le _ _),hw _ (Nat.sub_le _ _)]

theorem kernel_restrict (v w : ℕ→ℂ) (a e : ℕ) (i : Fin a) (j : Fin e) :
 kernel (extendVector (fun u : Fin a=>v u.val)) (extendVector (fun v : Fin e=>w v.val)) i.val j.val=
 kernel v w i.val j.val := by
 apply kernel_congr
 · intro l hl; simp [extendVector,show l<a by have := i.isLt; omega]
 · intro l hl; simp [extendVector,show l<e by have := j.isLt; omega]

theorem stable_of_displacement (a e k : ℕ) (ha : 0<a) (he : 0<e) (h : 2*(a+e) ≤ 2^k)
 (M : ℕ→ℕ→ℂ) (v w : ℕ→ℂ)
 (hrec : ∀ i j,i+1<a → j+1<e → M (i+1) (j+1)=M i j+v (i+1)*w (j+1)) :
 Layered (Matrix.fromBlocks (rectangularShear (fun i : Fin a=>fun j : Fin e=>M i.val j.val))
  0 0 (1 : Matrix (Fin (2^k)) (Fin (2^k)) ℂ)) (768*k+384) := by
 let row := fun j=>M 0 j-v 0*w j
 let col := fun i=>if i=0 then 0 else M i 0-v i*w 0
 let V:=fullKernel k a e (fun i=>v i.val) (fun j=>w j.val)
 let R:=fullKernel k a e (fun i=>delta i.val) (fun j=>row j.val)
 let C:=fullKernel k a e (fun i=>col i.val) (fun j=>delta j.val)
 have hL : SumLayered (V+R+C) (8*k+3) 24 :=
  ((fullKernel_sumLayered ..).add (fullKernel_sumLayered ..)).add (fullKernel_sumLayered ..)
 have heq : (V+R+C).submatrix (initialEmbedding (by omega : a ≤ 2^k)) (initialEmbedding (by omega : e ≤ 2^k))=
   (fun i : Fin a=>fun j : Fin e=>M i.val j.val) := by
  ext i j
  change V (initialEmbedding _ i) (initialEmbedding _ j) +
    R (initialEmbedding _ i) (initialEmbedding _ j) +
    C (initialEmbedding _ i) (initialEmbedding _ j) = _
  have hV := congr_fun (congr_fun (kernel_submatrix a e k ha he h (fun i=>v i.val) (fun j=>w j.val)) i) j
  have hR := congr_fun (congr_fun (kernel_submatrix a e k ha he h (fun i=>delta i.val) (fun j=>row j.val)) i) j
  have hC := congr_fun (congr_fun (kernel_submatrix a e k ha he h (fun i=>col i.val) (fun j=>delta j.val)) i) j
  change V _ _ = _ at hV
  change R _ _ = _ at hR
  change C _ _ = _ at hC
  rw [hV,hR,hC,kernel_restrict,kernel_restrict,kernel_restrict]
  exact (reconstruct a e ha he M v w hrec i.val j.val i.isLt j.isLt).symm
 have hs := hL.submatrix_stable (initialEmbedding (by omega : a ≤ 2^k)) (initialEmbedding (by omega : e ≤ 2^k))
 rw [heq] at hs
 simpa only [show 24*(4*(8*k+3)+4)=768*k+384 by omega] using hs
end ExactFourier.Displacement

end
end

section
noncomputable section
namespace ExactFourier.Displacement
open Layered

theorem small_stable (a e s c k : ℕ) (ha : a≤c) (he : e≤c)
 (hfft : 4*c≤2^k) (hspace : 2^k+2*c≤a+e+s)
 (M : ℕ→ℕ→ℂ) (v w : ℕ→ℂ)
 (hrec : ∀ i j,i+1<a → j+1<e → M (i+1) (j+1)=M i j+v (i+1)*w (j+1)) :
 Layered (Matrix.fromBlocks (rectangularShear (fun i : Fin a=>fun j : Fin e=>M i.val j.val))
  0 0 (1 : Matrix (Fin s) (Fin s) ℂ)) (768*k+384) := by
 by_cases ha0 : a=0
 · subst a; exact stable_empty_rows _ _
 by_cases he0 : e=0
 · subst e; exact stable_empty_cols _ _
 exact (stable_of_displacement a e k (by omega) (by omega) (by omega) M v w hrec).stable_scratch_mono (by omega)

theorem row_chunks (p a e s c k : ℕ) (ha : a≤p*c) (he : e≤c)
 (hfft : 4*c≤2^k) (hspace : 2^k+2*c≤a+e+s)
 (M : ℕ→ℕ→ℂ) (v w : ℕ→ℂ)
 (hrec : ∀ i j,i+1<a → j+1<e → M (i+1) (j+1)=M i j+v (i+1)*w (j+1)) :
 Layered (Matrix.fromBlocks (rectangularShear (fun i : Fin a=>fun j : Fin e=>M i.val j.val))
  0 0 (1 : Matrix (Fin s) (Fin s) ℂ)) (p*(768*k+384)) := by
 induction p generalizing a s M v with
 | zero =>
  have hz : a=0 := by omega
  subst a; exact stable_empty_rows _ _
 | succ p ih =>
  by_cases hac : a≤c
  · exact (small_stable a e s c k hac he hfft hspace M v w hrec).weaken (by
     have := Nat.le_mul_of_pos_left (768*k+384) (Nat.succ_pos p)
     omega)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hac))
  have h1 := small_stable c e (b+s) c k (le_refl _) he hfft (by omega) M v w
   (fun i j hi hj=>hrec i j (by omega) hj)
  have h2 := ih b (c+s) (by nlinarith [ha]) (by omega)
   (fun i j=>M (c+i) j) (fun i=>v (c+i)) (by
    intro i j hi hj
    simpa only [Nat.add_assoc] using hrec (c+i) j (by omega) hj)
  have hh := stable_rows_nat M h1 h2
  convert hh using 1; first | rfl | ext i j | ring

theorem all_chunks (q p a e s c k : ℕ) (ha : a≤p*c) (he : e≤q*c)
 (hfft : 4*c≤2^k) (hspace : 2^k+2*c≤a+e+s)
 (M : ℕ→ℕ→ℂ) (v w : ℕ→ℂ)
 (hrec : ∀ i j,i+1<a → j+1<e → M (i+1) (j+1)=M i j+v (i+1)*w (j+1)) :
 Layered (Matrix.fromBlocks (rectangularShear (fun i : Fin a=>fun j : Fin e=>M i.val j.val))
  0 0 (1 : Matrix (Fin s) (Fin s) ℂ)) (q*p*(768*k+384)) := by
 induction q generalizing e s M w with
 | zero =>
  have hz : e=0 := by omega
  subst e; exact stable_empty_cols _ _
 | succ q ih =>
  by_cases hec : e≤c
  · exact (row_chunks p a e s c k ha hec hfft hspace M v w hrec).weaken (by
     have := Nat.le_mul_of_pos_left (p*(768*k+384)) (Nat.succ_pos q)
     nlinarith)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hec))
  have h1 := row_chunks p a c (b+s) c k ha (le_refl _) hfft (by omega) M v w
   (fun i j hi hj=>hrec i j hi (by omega))
  have h2 := ih b (c+s) (by nlinarith [he]) (by omega)
   (fun i j=>M i (c+j)) (fun j=>w (c+j)) (by
    intro i j hi hj
    simpa only [Nat.add_assoc] using hrec i (c+j) hi (by omega))
  have hh := stable_rows_nat (fun i j=>M j i) h1.stable_rect_transpose h2.stable_rect_transpose
  have hh := hh.stable_rect_transpose
  change Layered (Matrix.fromBlocks (rectangularShear (fun i : Fin a=>fun j : Fin (c+b)=>M i.val j.val))
   0 0 (1 : Matrix (Fin s) (Fin s) ℂ)) (p*(768*k+384)+q*p*(768*k+384)) at hh
  have hn : p*(768*k+384)+q*p*(768*k+384)=(q+1)*p*(768*k+384) := by ring
  rw [hn] at hh
  exact hh
end ExactFourier.Displacement

end
end

section
noncomputable section
namespace ExactFourier.Layered
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem rect_single (i : α) (j : β) (c : ℂ) :
 Layered (rectangularShear (Matrix.single i j c)) 1 := by
 have hh : (Sum.inl i : α⊕β)≠Sum.inr j := by simp
 have h := (Layered.pair (!![1,c;0,1]) (by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  simp)).embed (Embedded.pair (Sum.inl i) (Sum.inr j) hh)
 rw [Embedded.pair_matrix] at h
 have he : (1 : Matrix (α⊕β) (α⊕β) ℂ)+Matrix.single (Sum.inl i) (Sum.inr j) c+
  Matrix.single (Sum.inr j) (Sum.inl i) 0=rectangularShear (Matrix.single i j c) := by
  ext a b
  cases a <;> cases b <;> simp [rectangularShear,Matrix.single,Matrix.one_apply]
 rw [he] at h
 exact h

theorem rect_finset_sum {τ : Type} (s : Finset τ) (G : τ→Matrix α β ℂ) (d : τ→ℕ)
 (h : ∀ i∈s,Layered (rectangularShear (G i)) (d i)) :
 Layered (rectangularShear (∑ i∈s,G i)) (∑ i∈s,d i) := by
 classical
 induction s using Finset.induction_on with
 | empty =>
  simp
  have he : rectangularShear (0 : Matrix α β ℂ)=1 := by
   ext i j; cases i <;> cases j <;> simp [rectangularShear,Matrix.one_apply]
  rw [he]
  exact identity
 | @insert a s ha ih =>
  rw [Finset.sum_insert ha,Finset.sum_insert ha]
  exact (h a (by simp)).rect_add (ih (fun i hi=>h i (by simp [hi])))

theorem rect_dense (G : Matrix α β ℂ) :
 Layered (rectangularShear G) (Fintype.card α*Fintype.card β) := by
 classical
 have hh := rect_finset_sum (Finset.univ : Finset (α×β))
  (fun ij=>Matrix.single ij.1 ij.2 (G ij.1 ij.2)) (fun _=>1)
  (fun ij _=>rect_single ij.1 ij.2 _)
 have he : (∑ ij : α×β,Matrix.single ij.1 ij.2 (G ij.1 ij.2))=G := by
  ext i j
  simp only [Matrix.sum_apply]
  simp [Matrix.single,Fintype.sum_prod_type,ite_and]
 simpa only [he,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,Fintype.card_prod] using hh
end ExactFourier.Layered

end
end

section
noncomputable section
namespace ExactFourier.Displacement
open Layered
/-- Exact-width displacement shear; dirty scratch is borrowed internally. -/
theorem exact_width (a e : ℕ) (M : ℕ→ℕ→ℂ) (v w : ℕ→ℂ)
 (hrec : ∀ i j,i+1<a → j+1<e → M (i+1) (j+1)=M i j+v (i+1)*w (j+1)) :
 Layered (rectangularShear (fun i : Fin a=>fun j : Fin e=>M i.val j.val))
  (2097152*(Nat.log 2 (a+e)+1)) := by
 by_cases hr : a+e<16
 · exact (rect_dense _).weaken (by simp only [Fintype.card_fin]; nlinarith [Nat.zero_le (Nat.log 2 (a+e))])
 let c := (a+e)/16
 have hc : 0<c := Nat.div_pos (by omega) (by decide)
 have hc16 : 16*c≤a+e := by simpa [c,Nat.mul_comm] using Nat.div_mul_le_self (a+e) 16
 have hcupper : a+e<16*(c+1) := by
  have h := Nat.mod_lt (a+e) (by decide : 0<16)
  have hh := Nat.mod_add_div (a+e) 16
  dsimp [c]
  omega
 let k := Nat.log 2 (4*c)+1
 have hfft : 4*c≤2^k := by
  exact Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide) (4*c))
 have hkpow : 2^k≤8*c := by
  have hh := Nat.pow_log_le_self 2 (by omega : 4*c≠0)
  dsimp [k]
  rw [pow_succ]
  omega
 have hk : k≤Nat.log 2 (a+e)+1 := by
  dsimp [k]
  exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) _
 have hh := all_chunks 32 32 a e 0 c k (by nlinarith) (by nlinarith) hfft (by omega) M v w hrec
 exact hh.stable_zero.weaken (by nlinarith)
end ExactFourier.Displacement

end
end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.ToeplitzCross
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
noncomputable section
namespace ExactFourier.ToeplitzLayers
open scoped BigOperators
open CoefficientTime

theorem cross_succ (s : ℕ) (h g : ℕ→ℂ) (i j : ℕ) (hi : s ≤ i) (hj : j+1 < s) :
 cross s h g (i+1) (j+1)=cross s h g i j-h (i+1-s)*g (s-(j+1)) := by
 have hs : s-j=(s-(j+1))+1 := by omega
 unfold cross
 rw [hs,Finset.sum_range_succ]
 simp only [Nat.add_sub_add_right]
 have he : i-j-(s-(j+1))=i+1-s := by omega
 rw [he]
 ring

theorem sum_upper_shift (s j : ℕ) (hj : j ≤  s) (f g : ℕ→ℂ) :
 (∑l∈Finset.range s,f l*(if j ≤  l then g (l-j) else 0))=
 ∑l∈Finset.range (s-j),f (j+l)*g l := by
 conv_lhs => rw [show s=j+(s-j) by omega,Finset.sum_range_add]
 have hz : (∑l∈Finset.range j,f l*(if j ≤  l then g (l-j) else 0))=0 := by
  apply Finset.sum_eq_zero
  intro l hl
  simp [show ¬j ≤  l by have := Finset.mem_range.mp hl; omega]
 rw [hz,zero_add]
 apply Finset.sum_congr rfl
 intro l hl
 simp

theorem cross_mul (s a : ℕ) (h g : PowerSeries ℂ) :
 lowerCross s a (PowerSeries.coeff · h) * truncMatrix s g =
 (fun i : Fin a=>fun j : Fin s=>cross s (PowerSeries.coeff · h) (PowerSeries.coeff · g) (s+i.val) j.val) := by
 ext i j
 simp only [Matrix.mul_apply,lowerCross,truncMatrix]
 rw [Fin.sum_univ_eq_sum_range (fun l=>PowerSeries.coeff (s+i.val-l) h *
  (if j.val ≤  l then PowerSeries.coeff (l-j.val) g else 0)) s,
  sum_upper_shift s j.val (Nat.le_of_lt j.isLt)
    (fun l=>PowerSeries.coeff (s+i.val-l) h) (fun l=>PowerSeries.coeff l g)]
 unfold cross
 apply Finset.sum_congr rfl
 intro l hl
 rw [Nat.sub_add_eq]

end ExactFourier.ToeplitzLayers

end
end

section
noncomputable section
namespace ExactFourier.ToeplitzLayers
open Layered CoefficientTime

theorem trunc_split (s a : ℕ) (f : PowerSeries ℂ) :
 Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (truncMatrix (s+a) f)=
 Matrix.fromBlocks (truncMatrix s f) 0 (lowerCross s a (PowerSeries.coeff · f)) (truncMatrix a f) := by
 ext i j
 rcases i with i|i <;> rcases j with j|j
 · simp [Matrix.reindex_apply,truncMatrix]
 · simp [Matrix.reindex_apply,truncMatrix,show ¬ s+j.val ≤ i.val by have := i.isLt; omega]
 · simp [Matrix.reindex_apply,truncMatrix,lowerCross,show j.val ≤ s+i.val by have := j.isLt; omega]
 · simp [Matrix.reindex_apply,truncMatrix,show s+i.val-(s+j.val)=i.val-j.val by omega]

theorem lower_shear {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
 {G : Matrix α β ℂ} {d : ℕ} (h : Layered (rectangularShear G) d) :
 Layered (Matrix.fromBlocks (1 : Matrix β β ℂ) 0 G (1 : Matrix α α ℂ)) d := by
 have hh := h.reindex (Equiv.sumComm α β)
 have he : Matrix.reindex (Equiv.sumComm α β) (Equiv.sumComm α β) (rectangularShear G)=
  Matrix.fromBlocks (1 : Matrix β β ℂ) 0 G (1 : Matrix α α ℂ) := by
  ext i j; cases i <;> cases j <;> rfl
 rw [he] at hh
 exact hh

theorem cross_layer (s a : ℕ) (f : PowerSeries ℂ) (hf : PowerSeries.constantCoeff f≠0) :
 Layered (Matrix.fromBlocks (1 : Matrix (Fin s) (Fin s) ℂ) 0
  (lowerCross s a (PowerSeries.coeff · f) * (truncMatrix s f)⁻¹)
  (1 : Matrix (Fin a) (Fin a) ℂ)) (2097152*(Nat.log 2 (a+s)+1)) := by
 rw [ScalarConvolution.truncMatrix_inv s f hf,cross_mul]
 apply lower_shear
 have hh := Displacement.exact_width a s
  (fun i j=>cross s (PowerSeries.coeff · f) (PowerSeries.coeff · f⁻¹) (s+i) j)
  (fun i=>-PowerSeries.coeff (s+i-s) f) (fun j=>PowerSeries.coeff (s-j) f⁻¹)
  (by
   intro i j hi hj
   have ht := cross_succ s (PowerSeries.coeff · f) (PowerSeries.coeff · f⁻¹) (s+i) j (by omega) hj
   simpa only [Nat.add_assoc,sub_eq_add_neg,neg_mul] using ht)
 exact hh

theorem recursion (s a d e : ℕ) (f : PowerSeries ℂ) (hf : PowerSeries.constantCoeff f≠0)
 (hs : Layered (truncMatrix s f) d) (ha : Layered (truncMatrix a f) e) :
 Layered (truncMatrix (s+a) f) (2097152*(Nat.log 2 (a+s)+1)+max d e) := by
 have hc := cross_layer s a f hf
 have hh := hc.mul (hs.parallel ha)
 have he : Matrix.fromBlocks (1 : Matrix (Fin s) (Fin s) ℂ) 0
  (lowerCross s a (PowerSeries.coeff · f) * (truncMatrix s f)⁻¹) (1 : Matrix (Fin a) (Fin a) ℂ) *
  Matrix.fromBlocks (truncMatrix s f) 0 0 (truncMatrix a f)=
  Matrix.fromBlocks (truncMatrix s f) 0 (lowerCross s a (PowerSeries.coeff · f)) (truncMatrix a f) := by
  rw [Matrix.fromBlocks_multiply]
  simp [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hs.unit)]
 rw [he,← trunc_split] at hh
 have hh := hh.reindex finSumFinEquiv
 have hh2 := reindex_inverse (e := finSumFinEquiv.symm) (truncMatrix (s+a) f)
 simp only [Equiv.symm_symm] at hh2
 rw [hh2] at hh
 exact hh
end ExactFourier.ToeplitzLayers

end
end

section
noncomputable section
namespace ExactFourier.ToeplitzLayers
open Layered CoefficientTime

theorem trunc_small (n : ℕ) (hn : n ≤ 1) (f : PowerSeries ℂ) (hf : PowerSeries.constantCoeff f ≠ 0) :
 Layered (truncMatrix n f) 1 := by
 have he : truncMatrix n f=Matrix.diagonal (fun _=>PowerSeries.constantCoeff f) := by
  ext i j
  have hi : i.val=0 := by have := i.isLt; omega
  have hj : j.val=0 := by have := j.isLt; omega
  have hij : i=j := Fin.ext (hi.trans hj.symm)
  subst j
  simp [truncMatrix,PowerSeries.coeff_zero_eq_constantCoeff]
 rw [he]
 exact mono _ (MonomialMatrix.diagonal _ (fun _=>hf))

theorem trunc_layers_pow (k n : ℕ) (hn : n ≤ 2^k) (f : PowerSeries ℂ)
 (hf : PowerSeries.constantCoeff f ≠ 0) :
 Layered (truncMatrix n f) (4194304*(k+1)^2) := by
 induction k generalizing n with
 | zero => exact (trunc_small n (by simpa using hn) f hf).weaken (by norm_num)
 | succ k ih =>
  let s := min n (2^k)
  let a := n-s
  have hsn : s ≤ n := Nat.min_le_left _ _
  have hsa : s+a=n := Nat.add_sub_of_le hsn
  have hs : s ≤ 2^k := Nat.min_le_right _ _
  have ha : a ≤ 2^k := by
   dsimp [a,s]
   rw [pow_succ] at hn
   omega
  have hh := recursion s a _ _ f hf (ih s hs) (ih a ha)
  rw [hsa,max_self] at hh
  have hlog : Nat.log 2 (a+s) ≤ k+1 := by
   have he : a+s=n := by omega
   rw [he]
   exact (Nat.log_mono_right hn).trans (by rw [Nat.log_pow (by decide)])
  exact hh.weaken (by nlinarith)

theorem trunc_layers (n : ℕ) (f : PowerSeries ℂ) (hf : PowerSeries.constantCoeff f ≠ 0) :
 Layered (truncMatrix n f) (4194304*(Nat.log 2 n+2)^2) := by
 have hh := trunc_layers_pow (Nat.log 2 n+1) n
  (Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide) n)) f hf
 exact hh
end ExactFourier.ToeplitzLayers

end
end

section
noncomputable section
namespace ExactFourier.Layered
variable {ι : Type} [Fintype ι] [LinearOrder ι]
/-- Symmetric Gaussian factorization, avoiding an appeal to LDU uniqueness. -/
theorem symmetric_triangular {F P N : Matrix ι ι ℂ} {d : ℕ}
 (hN : Layered N d) (hP : IsUnit P) (hU : P.IsUpperTriangular)
 (hL : N.IsLowerTriangular) (hFP : F*P=N) (hF : F.transpose=F) :
 Layered F (2*d+1) := by
 let D := P.transpose*N
 have hDu : IsUnit D := ((Matrix.isUnit_transpose _).mpr hP).mul hN.unit
 have hDt : D.IsLowerTriangular := hU.transpose.mul hL
 have hsym : D.transpose=D := by
  dsimp [D]
  rw [Matrix.transpose_mul,← hFP,Matrix.transpose_mul,hF,Matrix.transpose_transpose]
  exact Matrix.mul_assoc _ _ _
 have hdiag : D=Matrix.diagonal (fun i=>D i i) := by
  ext i j
  by_cases hij : i=j
  · subst j; simp
  rw [Matrix.diagonal_apply_ne _ hij]
  rcases lt_or_gt_of_ne hij with hl|hl
  · exact hDt hl
  · have hh := hDt hl
    have he := congr_fun (congr_fun hsym i) j
    exact he.symm.trans hh
 have hDn : ∀ i,D i i≠0 := by
  rw [hdiag] at hDu
  intro i
  exact isUnit_iff_ne_zero.mp (Pi.isUnit_iff.mp (Matrix.isUnit_diagonal.mp hDu) i)
 have hDm : MonomialMatrix D := hdiag ▸ MonomialMatrix.diagonal _ hDn
 have ht : N.transpose=P.transpose*F := by rw [← hFP,Matrix.transpose_mul,hF]
 have hid : N*D⁻¹*N.transpose=F := by
  rw [ht]
  dsimp [D]
  rw [Matrix.mul_inv_rev]
  rw [← Matrix.mul_assoc N N⁻¹,Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hN.unit)]
  simp only [Matrix.one_mul,← Matrix.mul_assoc]
  rw [Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp ((Matrix.isUnit_transpose _).mpr hP)),Matrix.one_mul]
 have hh := (hN.mul (Layered.mono _ hDm).inverse).mul hN.transpose
 rw [hid] at hh
 simpa only [show d+1+d=2*d+1 by omega] using hh
end ExactFourier.Layered

end
end

section
noncomputable section
namespace ExactFourier.NewtonFourier
open Layered CoefficientTime

theorem N_toeplitz {n : ℕ} {ω : ℂ} (hω : IsPrimitiveRoot ω n) :
 N n ω=Matrix.diagonal (fun i : Fin n=>H ω i.val) * truncMatrix n (invH ω) *
  Matrix.diagonal (fun i : Fin n=>scale ω i.val) := by
 ext i j
 rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
 change (newton ω j.val).eval (ω^i.val)=H ω i.val *
  (if j.val ≤ i.val then PowerSeries.coeff (i.val-j.val) (invH ω) else 0) * scale ω j.val
 by_cases hij : j.val ≤ i.val
 · rw [ite_eq_left hij]
   simp only [invH,PowerSeries.coeff_mk]
   have hh := eval_factor ω i.val j.val hij
   have hH := H_ne_zero hω (show i.val-j.val < n by have := i.isLt; omega)
   apply (mul_right_cancel₀ hH)
   calc
    (newton ω j.val).eval (ω^i.val)*H ω (i.val-j.val)=scale ω j.val*H ω i.val := hh
    _ = (H ω i.val*(H ω (i.val-j.val))⁻¹*scale ω j.val)*H ω (i.val-j.val) := by field_simp
 · rw [ite_eq_right hij,mul_zero,zero_mul]
   exact newton_eval_zero ω i.val j.val (by omega)

theorem P_unit (n : ℕ) (ω : ℂ) : IsUnit (P n ω) := by
 apply (Matrix.isUnit_iff_isUnit_det _).mpr
 have hh := Matrix.det_matrixOfPolynomials (fun i : Fin n=>newton ω i.val)
  (fun i=>newton_natDegree ω i.val) (fun i=>newton_monic ω i.val)
 change (P n ω).det=1 at hh
 rw [hh]
 exact isUnit_one

theorem N_layers {n : ℕ} (hn : 0 < n) {ω : ℂ} (hω : IsPrimitiveRoot ω n) :
 Layered (N n ω) (4194304*(Nat.log 2 n+2)^2+2) := by
 rw [N_toeplitz hω]
 have h1 := Layered.mono _ (MonomialMatrix.diagonal (fun i : Fin n=>H ω i.val) (fun i=>H_ne_zero hω i.isLt))
 have h2 := ToeplitzLayers.trunc_layers n (invH ω) (by simp)
 have h3 := Layered.mono _ (MonomialMatrix.diagonal (fun i : Fin n=>scale ω i.val)
  (fun i=>scale_ne_zero (hω.ne_zero (by omega)) i.val))
 have hh := (h1.mul h2).mul h3
 simpa only [show 1+4194304*(Nat.log 2 n+2)^2+1=4194304*(Nat.log 2 n+2)^2+2 by omega] using hh

/-- Exact-width Fourier layer theorem, with an absolute constant and a stronger
quadratic logarithmic bound. -/
theorem dft_layers {n : ℕ} (hn : 0 < n) {ω : ℂ} (hω : IsPrimitiveRoot ω n) :
 Layered (RadixTwo.dft n ω) (8388608*(Nat.log 2 n+2)^2+5) := by
 have hh := (N_layers hn hω).symmetric_triangular (P_unit n ω) (P_upper n ω) (N_lower n ω)
  (dft_mul_P n ω) (by ext i j; simp [RadixTwo.dft,Nat.mul_comm])
 simpa only [show 2*(4194304*(Nat.log 2 n+2)^2+2)+1=8388608*(Nat.log 2 n+2)^2+5 by omega] using hh
end ExactFourier.NewtonFourier

end
end

section
noncomputable section
namespace ExactFourier
namespace FourierCRT
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem char_nat {n : ℕ} (ψ : AddChar (ZMod n) ℂ) (k : ℕ) : ψ (k : ZMod n)=ψ 1^k := by
 simpa [nsmul_eq_mul] using ψ.map_nsmul_eq_pow k 1

theorem root_primitive {n : ℕ} (ψ : AddChar (ZMod n) ℂ) (hi : Function.Injective ψ) :
 IsPrimitiveRoot (ψ 1) n := by
 constructor
 · rw [← char_nat,ZMod.natCast_self,ψ.map_zero_eq_one]
 · intro k hk
   apply (ZMod.natCast_eq_zero_iff k n).mp
   apply hi
   rw [char_nat,ψ.map_zero_eq_one,hk]

theorem singleAdd_injective
    {ι : Type} [Fintype ι] [DecidableEq ι] (r : ι→ℕ) (i : ι) : Function.Injective (singleAdd r i) := by
 intro x y h
 have hh := congrFun h i
 simpa [singleAdd] using hh

theorem sum_singleAdd (r : ι→ℕ) (x : ∀ i,ZMod (r i)) : ∑ i,singleAdd r i (x i)=x := by
 ext j
 simp only [Finset.sum_apply,singleAdd,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
 rw [Finset.sum_eq_single j]
 · simp
 · intro i hi hij
   simp [Function.update_of_ne (Ne.symm hij)]
 · simp

theorem char_sum {R : Type} [AddCommMonoid R] (ψ : AddChar R ℂ) (x : ι→R) :
 ψ (∑ i,x i)=∏ i,ψ (x i) := by
 have hh : ∀ s : Finset ι,ψ (∑ i∈s,x i)=∏ i∈s,ψ (x i) := by
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi,ψ.map_add_eq_mul,ih]
 exact hh Finset.univ

theorem component_injective (r : ι→ℕ) (hn : Pairwise (fun i j=>Nat.Coprime (r i) (r j)))
 [NeZero (∏ i,r i)] (i : ι) : Function.Injective (component r hn i) :=
 ZMod.injective_stdAddChar.comp ((ZMod.prodEquivPi r hn).symm.injective.comp (singleAdd_injective r i))

theorem character_factor (r : ι→ℕ) (hn : Pairwise (fun i j=>Nat.Coprime (r i) (r j)))
 [NeZero (∏ i,r i)] (x : ∀ i,ZMod (r i)) :
 ZMod.stdAddChar ((ZMod.prodEquivPi r hn).symm x)=∏ i,component r hn i (x i) := by
 let ψ := ZMod.stdAddChar.compAddMonoidHom (ZMod.prodEquivPi r hn).symm.toAddMonoidHom
 change ψ x=∏ i,ψ (singleAdd r i (x i))
 rw [← char_sum,sum_singleAdd]

theorem standard_root (n : ℕ) [NeZero n] : ZMod.stdAddChar (1 : ZMod n)=zeta n := by
 have hh := ZMod.stdAddChar_coe (N := n) (1 : ℤ)
 simpa [zeta] using hh

theorem factorization (r : ι→ℕ) (hr : ∀ i,0<r i)
 (hn : Pairwise (fun i j=>Nat.Coprime (r i) (r j))) :
 ∃ ω : ι→ℂ,(∀ i,IsPrimitiveRoot (ω i) (r i)) ∧
 ∃ e : Fin (∏ i,r i) ≃ (∀ i,Fin (r i)),
 Matrix.reindex e e (fourierMatrix (∏ i,r i))=
 PiTensor.matrix (fun i=>RadixTwo.dft (r i) (ω i)) := by
 let : ∀ i,NeZero (r i) := fun i=>⟨ne_of_gt (hr i)⟩
 let : NeZero (∏ i,r i) := ⟨Finset.prod_ne_zero_iff.mpr (fun i _=>ne_of_gt (hr i))⟩
 let c := ZMod.prodEquivPi r hn
 let e := (finZMod (∏ i,r i)).trans (c.toEquiv.trans (Equiv.piCongrRight (fun i=>(finZMod (r i)).symm)))
 refine ⟨fun i=>component r hn i 1,fun i=>root_primitive _ (component_injective r hn i),e,?_⟩
 ext x y
 obtain ⟨j,rfl⟩ := e.surjective x
 obtain ⟨k,rfl⟩ := e.surjective y
 simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply]
 have hj : c (j.val : ZMod (∏ i,r i))=fun i=>((e j i).val : ZMod (r i)) := by
  funext i
  change c _ i=(((finZMod (r i)).symm (c (j.val : ZMod (∏ i,r i)) i)).val : ZMod (r i))
  exact (finZMod (r i)).apply_symm_apply _ |>.symm
 have hk : c (k.val : ZMod (∏ i,r i))=fun i=>((e k i).val : ZMod (r i)) := by
  funext i
  change c _ i=(((finZMod (r i)).symm (c (k.val : ZMod (∏ i,r i)) i)).val : ZMod (r i))
  exact (finZMod (r i)).apply_symm_apply _ |>.symm
 have hprod : c (((j.val*k.val : ℕ) : ZMod (∏ i,r i)))=
     fun i=>(((e j i).val*(e k i).val : ℕ) : ZMod (r i)) := by
  rw [Nat.cast_mul,map_mul,hj,hk]
  ext i; simp
 have hh := character_factor r hn (fun i=>(((e j i).val*(e k i).val : ℕ) : ZMod (r i)))
 rw [← hprod,c.symm_apply_apply,char_nat,standard_root] at hh
 simpa only [PiTensor.matrix,RadixTwo.dft,fourierMatrix,char_nat] using hh
end FourierCRT
end ExactFourier

end
end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.Main
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
noncomputable section
namespace ExactFourier.PrimeInventory
open Nat Real

theorem count_fourth (M : ℕ) (hM : 10≤M) : M≤Nat.primeCounting (M^4) := by
 have hm : (10:ℝ)≤M := by exact_mod_cast hM
 have hm0 : (0:ℝ)<M := by linarith
 have hs : (100:ℝ)≤(M : ℝ)^2 := by nlinarith
 have hn : (1:ℝ)<(M : ℝ)^4 := by nlinarith [sq_nonneg ((M : ℝ)^2-1)]
 have hlpos : 0<Real.log ((M : ℝ)^4) := Real.log_pos hn
 have hl : Real.log ((M : ℝ)^4)=4*Real.log M := by rw [Real.log_pow]; norm_num
 have hlog : Real.log (M : ℝ)≤M := (Real.log_le_sub_one_of_pos hm0).trans (by linarith)
 have hlog2 : (1/2:ℝ)≤Real.log 2 := by linarith [Real.log_two_gt_d9]
 have hlog21 : Real.log 2≤1 := by linarith [Real.log_two_lt_d9]
 have hb : Real.log ((M : ℝ)^4+1)≤1+4*M := by
  have h1 := Real.log_le_log (by positivity : (0:ℝ)<(M : ℝ)^4+1)
    (show (M : ℝ)^4+1≤2*(M : ℝ)^4 by linarith)
  rw [Real.log_mul (by norm_num) (by positivity),hl] at h1
  linarith
 have hs4 : 100*(M : ℝ)^2≤(M : ℝ)^4 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg (M : ℝ))]
 have hn1 : (M : ℝ)*Real.log ((M : ℝ)^4)≤(M : ℝ)^4*Real.log 2-Real.log ((M : ℝ)^4+1) := by
  rw [hl]
  have h1 := mul_le_mul_of_nonneg_left hlog (show (0:ℝ)≤4*M by positivity)
  have h2 := mul_le_mul_of_nonneg_left hlog2 (show (0:ℝ)≤(M : ℝ)^4 by positivity)
  nlinarith only [h1,h2,hb,hs4,hs,hm]
 have hh := Chebyshev.pi_ge (M^4)
 have hlower : (M : ℝ)≤((M : ℝ)^4*Real.log 2-Real.log ((M : ℝ)^4+1))/Real.log ((M : ℝ)^4) :=
  (le_div_iff₀ hlpos).mpr hn1
 have hh' : (M : ℝ)≤Nat.primeCounting (M^4) := by
  apply hlower.trans
  simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_one] using hh
 exact_mod_cast hh'

theorem family (q m : ℕ) : ∃ r : Fin m→ℕ,
 (∀ i,Nat.Prime (r i)) ∧ Function.Injective r ∧
 (∀ i,2*q≤r i) ∧ (∀ i,r i≤upper q m) := by
 let V := Nat.primesLE (upper q m)
 let S := V.filter (fun p=>2*q≤p)
 let T := V.filter (fun p=>¬2*q≤p)
 have hcard := Finset.card_filter_add_card_filter_not (s := V) (fun p=>2*q≤p)
 have ht : T.card≤2*q := by
  have hsub : T⊆Finset.range (2*q) := by
   intro p hp
   exact Finset.mem_range.mpr (lt_of_not_ge (Finset.mem_filter.mp hp).2)
  simpa only [Finset.card_range] using Finset.card_le_card hsub
 have hv : m+2*q≤V.card := by
  rw [show V=Nat.primesLE (upper q m) from rfl,Nat.primesLE_card_eq_primeCounting]
  have hh : m + 2*q ≤ m + 2*q + 10 := by omega
  exact hh.trans (count_fourth _ (by omega))
 have hs : m≤S.card := by change S.card+T.card=V.card at hcard; omega
 obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin m) (β := S) (by simpa using hs)
 refine ⟨fun i=>(e i).val,fun i=>?_,fun i j h=>e.injective (Subtype.ext h),fun i=>?_,fun i=>?_⟩
 · exact Nat.prime_of_mem_primesLE (Finset.mem_filter.mp (e i).property).1
 · exact (Finset.mem_filter.mp (e i).property).2
 · exact Nat.le_of_mem_primesLE (Finset.mem_filter.mp (e i).property).1

theorem family_coprime {m : ℕ} {r : Fin m→ℕ} (hr : ∀ i,Nat.Prime (r i))
 (hi : Function.Injective r) : Pairwise (fun i j=>Nat.Coprime (r i) (r j)) := by
 intro i j hij
 exact (Nat.coprime_primes (hr i) (hr j)).mpr (fun h=>hij (hi h))
end ExactFourier.PrimeInventory

end
end

section
noncomputable section
namespace ExactFourier.FourierTransfer
open CircuitCost

theorem depth_bound (q m : ℕ) :
 (depth q m : ℝ)≤536870917*(Real.log ((m:ℝ)+2*q+10)+1)^2 := by
 let x : ℝ := (m:ℝ)+2*q+10
 have hx : 1≤x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) m,Nat.cast_nonneg (α := ℝ) q]
 have hl : 0≤Real.log x := Real.log_nonneg hx
 have hu : (PrimeInventory.upper q m : ℝ)=x^4 := by simp [PrimeInventory.upper,x]
 have hlog := Real.natLog_le_logb (PrimeInventory.upper q m) 2
 rw [hu,Real.logb,Real.log_pow] at hlog
 norm_num only [Nat.cast_ofNat] at hlog
 have h2 : (1/2:ℝ)≤Real.log 2 := by linarith [Real.log_two_gt_d9]
 have h2p : 0<Real.log 2 := Real.log_pos (by norm_num)
 have hh : (Nat.log 2 (PrimeInventory.upper q m) : ℝ)≤8*Real.log x := by
  apply hlog.trans
  apply (div_le_iff₀ h2p).mpr
  nlinarith [mul_nonneg hl (sub_nonneg.mpr h2)]
 have hb : (Nat.log 2 (PrimeInventory.upper q m) : ℝ)+2≤8*(Real.log x+1) := by linarith
 have hb0 : 0≤(Nat.log 2 (PrimeInventory.upper q m) : ℝ)+2 := by positivity
 have hsq := sq_le_sq₀ hb0 (by positivity : 0≤8*(Real.log x+1)) |>.mpr hb
 change (depth q m : ℝ)≤536870917*(Real.log x+1)^2
 simp only [depth,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
 nlinarith [sq_nonneg (Real.log x)]

theorem family_cost {q h : ℕ} (A : Matrix (Fin q) (Fin q) ℂ) (hq : 2≤q)
 (gen : ∀ M : Matrix (Fin q) (Fin q) ℂ,IsUnit M → PositiveGeneration.Pattern A h M)
 {a C : ℝ} (ha : 0≤a) (hC : 0≤C)
 (amp : ∀ k,(cost (TensorAxis.power A k) : ℝ)≤C*(q : ℝ)^k*(k+1 : ℝ)^a)
 (m : ℕ) : ∃ n : ℕ,2^m≤n ∧
 (cost (fourierMatrix n) : ℝ)≤536870917*(q*(h+1)+1 : ℕ)*(C+1)*n*
   (Real.log ((m:ℝ)+2*q+10)+1)^2*((m:ℝ)+2*q+10)^a := by
 obtain ⟨r,hr,hi,hlo,hup⟩ := PrimeInventory.family q m
 obtain ⟨ω,hω,e,he⟩ := FourierCRT.factorization r (fun i=>(hr i).pos)
   (PrimeInventory.family_coprime hr hi)
 let n := ∏ i,r i
 have hn : 2^m≤n := by
  have hp := Finset.prod_le_prod' (fun i (_ : i∈(Finset.univ : Finset (Fin m)))=>(hr i).two_le)
  simpa [n] using hp
 have hlayer : ∀ i,Layered (RadixTwo.dft (r i) (ω i)) (depth q m) := by
  intro i
  apply (NewtonFourier.dft_layers (hr i).pos (hω i)).weaken
  dsimp [depth]
  have hh := Nat.log_mono_right (b := 2) (hup i)
  gcongr
 have hc := ParallelTensorCost.layered_cost ha hC amp hq gen m (depth q m)
   (fun i=>Fin (r i)) (fun i=>RadixTwo.dft (r i) (ω i)) hlayer
   (fun i=>by simpa using hlo i)
 rw [← he,CircuitCost.cost_reindex] at hc
 simp only [Fintype.card_pi,Fintype.card_fin] at hc
 let x : ℝ := (m:ℝ)+2*q+10
 have hx : 1≤x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) m,Nat.cast_nonneg (α := ℝ) q]
 have hxm : (m:ℝ)+1≤x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) q]
 have hp := Real.rpow_le_rpow (by positivity : (0:ℝ)≤(m:ℝ)+1) hxm ha
 have hp1 : 1≤x^a := Real.one_le_rpow hx ha
 have hbudget : C*((m:ℝ)+1)^a+1≤(C+1)*x^a := by nlinarith
 have hd := depth_bound q m
 have hb0 : 0≤C*((m:ℝ)+1)^a+1 := by positivity
 refine ⟨n,hn,hc.trans ?_⟩
 change ((depth q m*(q*(h+1)+1) : ℕ):ℝ)*(C*(n:ℝ)*((m:ℝ)+1)^a+(n:ℝ))≤_
 calc
  _ = (depth q m : ℝ)*(q*(h+1)+1 : ℕ)*n*(C*((m:ℝ)+1)^a+1) := by push_cast; ring
  _ ≤ (536870917*(Real.log x+1)^2)*(q*(h+1)+1 : ℕ)*n*((C+1)*x^a) := by
   exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)) (Nat.cast_nonneg n)) hbudget hb0 (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg n))
  _ = _ := by dsimp [x]; ring
end ExactFourier.FourierTransfer

end
end

section
noncomputable section
namespace ExactFourier.FourierTransfer
open Filter Topology Asymptotics

theorem log_square_littleO {a : ℝ} (ha : a<1) :
 (fun x : ℝ=>(Real.log x+1)^2)=o[atTop] (fun x : ℝ=>x^(1-a)) := by
 have hs : 0<1-a := by linarith
 have h2 := isLittleO_log_rpow_rpow_atTop (2 : ℝ) hs
 have h2' : (fun x : ℝ=>(Real.log x)^2)=o[atTop] (fun x : ℝ=>x^(1-a)) := by
  simpa only [Real.rpow_two] using h2
 have h1 := (isLittleO_log_rpow_atTop hs).const_mul_left (2 : ℝ)
 have h0 : (fun _ : ℝ=>(1:ℝ))=o[atTop] (fun x : ℝ=>x^(1-a)) := by
  apply (isLittleO_const_left_of_ne one_ne_zero).mpr
  simpa only [Real.norm_eq_abs,Function.comp_def] using tendsto_abs_atTop_atTop.comp (tendsto_rpow_atTop hs)
 exact ((h2'.add h1).add h0).congr_left (fun x=>by ring)

theorem log_power_ratio {a : ℝ} (ha : a<1) :
 Tendsto (fun x : ℝ=>(Real.log x+1)^2*x^a/x) atTop (𝓝 0) := by
 have ht := (log_square_littleO ha).tendsto_div_nhds_zero
 apply ht.congr'
 filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
 rw [Real.rpow_sub hx,Real.rpow_one]
 field_simp

theorem shifted_log_power_ratio {a c : ℝ} (ha : a<1) :
 Tendsto (fun m : ℕ=>(Real.log ((m:ℝ)+c)+1)^2*((m:ℝ)+c)^a/(m:ℝ)) atTop (𝓝 0) := by
 have ht : Tendsto (fun m : ℕ=>(m:ℝ)+c) atTop atTop :=
  (tendsto_atTop_add_const_right atTop c tendsto_id).comp tendsto_natCast_atTop_atTop
 have h1 := (log_power_ratio ha).comp ht
 have h2 : Tendsto (fun m : ℕ=>((m:ℝ)+c)/(m:ℝ)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).add ((tendsto_const_nhds (x := c)).mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)))
  apply (show Tendsto (fun m : ℕ=>1+c*(m:ℝ)⁻¹) atTop (𝓝 1) by simpa using h).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  have hm' : (m:ℝ)≠0 := by exact_mod_cast (ne_of_gt hm)
  field_simp
 have h := h1.mul h2
 apply (show Tendsto (fun m : ℕ=>((Real.log ((m:ℝ)+c)+1)^2*((m:ℝ)+c)^a/((m:ℝ)+c))*(((m:ℝ)+c)/(m:ℝ))) atTop (𝓝 0) by simpa using h).congr'
 filter_upwards [ht.eventually (eventually_gt_atTop (0:ℝ))] with m hm
 field_simp
end ExactFourier.FourierTransfer

end
end

section
noncomputable section
namespace ExactFourier.CircuitCost

theorem exists_circuit {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
 ∃ C : Circuit n,C.size=cost M ∧ C.Computes M := by
 obtain ⟨T,hT,ht⟩ := optimal M
 let e := Fintype.equivFin (Fin n)
 let D : LinearDAG n n := (T.circuit.withInputs e.symm).withOutputs e
 let C : Circuit n := ⟨D.size,D.program,D.outputs⟩
 refine ⟨C,?_,?_⟩
 · change D.size=cost M
   change (T.circuit.withInputs e.symm).size=cost M
   rw [LinearDAG.size_withInputs]
   exact hT
 · intro x
   change D.eval x=M.mulVec x
   rw [LinearDAG.eval_withOutputs,LinearDAG.eval_withInputs]
   exact ht x
end ExactFourier.CircuitCost

end
end

section
noncomputable section
namespace ExactFourier
open Filter Topology
open CircuitCost

/-- An actual finite win transfers to arbitrarily large exact Fourier DAGs,
with every scalar multiplication charged. -/
theorem win_to_fourier_oai (win : FiniteWinStatement) : MainStatement := by
 obtain ⟨q,A,hA,hn,b,hb,W,hW,hw⟩ := win
 have hn' : ¬MonomialMatrix A := hn
 obtain ⟨h,hh,gen⟩ := PositiveGeneration.positive_generation A hA hn'
 obtain ⟨a,C,ha,ha1,hC,amp⟩ := Amplification.tensor_amplification A hb W hW hw
 have hq : 2≤q := by
  obtain ⟨k,i,j,hij,_⟩ := PositiveGeneration.exists_nondiagonal_projector A hA hn'
  have hne : i.val≠j.val := fun e=>hij (Fin.ext e)
  have hi := i.isLt
  have hj := j.isLt
  omega
 intro c hc N₀ hN₀
 let K : ℝ := 536870917*(q*(h+1)+1 : ℕ)*(C+1)
 have hK : 0<K := by dsimp [K]; positivity
 have ht := (FourierTransfer.shifted_log_power_ratio (c := (2:ℝ)*q+10) ha1).const_mul K
 have hlim : Tendsto (fun m : ℕ=>K*(Real.log ((m:ℝ)+2*q+10)+1)^2*((m:ℝ)+2*q+10)^a/(m:ℝ)) atTop (𝓝 0) := by
  convert ht using 1 <;> try simp only [mul_zero]
  funext m
  simp only [add_assoc]
  ring
 have hsmall : ∀ᶠ m : ℕ in atTop,K*(Real.log ((m:ℝ)+2*q+10)+1)^2*((m:ℝ)+2*q+10)^a/(m:ℝ)<c :=
  hlim.eventually (eventually_lt_nhds hc)
 obtain ⟨m,hm,hmsmall⟩ := ((eventually_ge_atTop N₀).and hsmall).exists
 have hmpos : 0 < m := by omega
 have hmR : (0:ℝ)< m := by exact_mod_cast hmpos
 obtain ⟨n,hnpow,hncost⟩ := FourierTransfer.family_cost A hq gen ha.le hC.le amp m
 have hmn : m≤n := (Nat.le_of_lt (Nat.lt_two_pow_self (n := m))).trans hnpow
 have hnpos : 0 < n := hmpos.trans_le hmn
 have hnR : (0:ℝ)< n := by exact_mod_cast hnpos
 have hlog : (m:ℝ)≤Real.logb 2 (n:ℝ) := by
  have hp : (2:ℝ)^m≤(n:ℝ) := by exact_mod_cast hnpow
  have hl := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity : (0:ℝ)<(2:ℝ)^m) hp
  simpa only [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one] using hl
 have hstrict : K*(Real.log ((m:ℝ)+2*q+10)+1)^2*((m:ℝ)+2*q+10)^a<c*(m:ℝ) :=
  (div_lt_iff₀ hmR).mp hmsmall
 have hcost : (cost (fourierMatrix n) : ℝ)<c*(n:ℝ)*Real.logb 2 (n:ℝ) := by
  calc
   _ ≤ (n:ℝ)*(K*(Real.log ((m:ℝ)+2*q+10)+1)^2*((m:ℝ)+2*q+10)^a) := by
    convert hncost using 1 ; dsimp [K] ; ring
   _ < (n:ℝ)*(c*(m:ℝ)) := mul_lt_mul_of_pos_left hstrict hnR
   _ ≤ c*(n:ℝ)*Real.logb 2 (n:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hlog (mul_nonneg hc.le hnR.le)
    nlinarith only [hh]
 obtain ⟨D,hD,hd⟩ := CircuitCost.exists_circuit (fourierMatrix n)
 exact ⟨n,hm.trans hmn,D,hd,by simpa only [hD] using hcost⟩
end ExactFourier

end
end

end OAI
end

theorem OAI.ExactFourier.win_to_fourier : type_of% @OAI.ExactFourier.win_to_fourier_oai := @OAI.ExactFourier.win_to_fourier_oai

end

section -- 77411532-256a-4bc7-9318-6070dce9654b


section
-- module Solutions.OAIQW_ExactFourier.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. -/
section OAICompat434
theorem dite_eq_left {α : Sort _} {p : Prop} {_ : Decidable p} {a : p → α} {b : ¬p → α} (h : p) :
    (if hp : p then a hp else b hp) = a h := dif_pos h
theorem dite_eq_right {α : Sort _} {p : Prop} {_ : Decidable p} {a : p → α} {b : ¬p → α} (h : ¬p) :
    (if hp : p then a hp else b hp) = b h := dif_neg h
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.Shears
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier

theorem Gate.eval_add {w : ℕ} (g : Gate w) (v v' : Fin w → ℂ) :
    g.eval (v + v') = g.eval v + g.eval v' := by
  cases g <;> simp only [Gate.eval, Pi.add_apply] <;> ring

theorem snoc_add {n : ℕ} (v v' : Fin n → ℂ) (a a' : ℂ) :
    (Fin.snoc (v + v') (a + a') : Fin (n + 1) → ℂ) =
      (Fin.snoc v a : Fin (n + 1) → ℂ) + (Fin.snoc v' a' : Fin (n + 1) → ℂ) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

theorem Program.dirtyEval_add {n k : ℕ} (p : Program n k)
    (x x' : Fin n → ℂ) (z z' : Fin k → ℂ) :
    p.dirtyEval (x + x') (z + z') = p.dirtyEval x z + p.dirtyEval x' z' := by
  induction p with
  | nil => simpa [Program.dirtyEval] using snoc_add x x' 0 0
  | @step k p g ih =>
      simp only [Program.dirtyEval]
      rw [show Fin.init (z + z') = Fin.init z + Fin.init z' from rfl,
        ih, Gate.eval_add]
      have e : (z + z') (Fin.last k) + (g.eval (p.dirtyEval x (Fin.init z)) + g.eval (p.dirtyEval x' (Fin.init z'))) =
          (z (Fin.last k) + g.eval (p.dirtyEval x (Fin.init z))) +
            (z' (Fin.last k) + g.eval (p.dirtyEval x' (Fin.init z'))) := by
        simp only [Pi.add_apply]; ring
      rw [e]
      exact snoc_add _ _ _ _

theorem Program.dirtyEval_clean {n k : ℕ} (p : Program n k) (x : Fin n → ℂ) :
    p.dirtyEval x 0 = p.eval x := by
  induction p with
  | nil => rfl
  | @step k p g ih =>
      simp only [Program.dirtyEval, Program.eval]
      rw [show Fin.init (0 : Fin (k + 1) → ℂ) = 0 from rfl, ih]
      simp

/-- Exact identity behind the two replays (`fft:dirty-forward`, `fft:dirty-output`). -/
theorem Program.dirtyEval_split {n k : ℕ} (p : Program n k)
    (x : Fin n → ℂ) (z : Fin k → ℂ) :
    p.dirtyEval x z = p.eval x + p.dirtyEval 0 z := by
  simpa only [add_zero, zero_add, Program.dirtyEval_clean] using
    p.dirtyEval_add x 0 0 z

end ExactFourier

namespace ExactFourier

theorem readCoord_congr_except {ι : Type*} (d : ι) (r : Option ι)
    (h : ∀ i, r = some i → d ≠ i) (v v' : ι → ℂ)
    (hv : ∀ i, i ≠ d → v' i = v i) : readCoord r v' = readCoord r v := by
  cases r with
  | none => rfl
  | some i => exact hv i (h i rfl).symm

/-- Adding one permitted reference uses at most one elementary coordinate shear. -/
theorem add_reference {ι : Type*} (d : ι) (r : Option ι) (c : ℂ)
    (h : ∀ i, r = some i → d ≠ i) :
    ∃ W : List (Shear ι), W.length ≤ 1 ∧ ∀ v : ι → ℂ,
      runShears W v d = v d + c * readCoord r v ∧
      ∀ i, i ≠ d → runShears W v i = v i := by
  classical
  cases r with
  | none =>
      refine ⟨[], by simp, ?_⟩
      intro v
      simp [readCoord]
  | some j =>
      refine ⟨[⟨d, j, h j rfl, c⟩], by simp, ?_⟩
      intro v
      constructor
      · simp [readCoord, Shear.act]
      · intro i hi
        simp [Shear.act, hi]

/-- A gate's two (or one) distinct-from-destination reads, with repeated operands allowed. -/
theorem add_gate {ι : Type*} {w : ℕ} (d : ι) (refs : Fin w → Option ι)
    (h : ∀ a j, refs a = some j → d ≠ j) (g : Gate w) :
    ∃ W : List (Shear ι), W.length ≤ 2 ∧ ∀ v : ι → ℂ,
      runShears W v d = v d + g.eval (fun a => readCoord (refs a) v) ∧
      ∀ i, i ≠ d → runShears W v i = v i := by
  classical
  cases g with
  | scale c a =>
      obtain ⟨W, hw, he⟩ := add_reference d (refs a) c (h a)
      exact ⟨W, hw.trans (by omega), he⟩
  | add a b =>
      obtain ⟨W, hw, he⟩ := add_reference d (refs a) 1 (h a)
      obtain ⟨V, hv, hf⟩ := add_reference d (refs b) 1 (h b)
      refine ⟨W ++ V, by simp only [List.length_append]; omega, ?_⟩
      intro v
      rw [runShears_append]
      constructor
      · rw [(hf _).1, (he v).1,
          readCoord_congr_except d (refs b) (h b) v (runShears W v) (he v).2]
        simp only [Gate.eval, one_mul]
        ring
      · intro i hi
        rw [(hf _).2 i hi, (he v).2 i hi]
  | sub a b =>
      obtain ⟨W, hw, he⟩ := add_reference d (refs a) 1 (h a)
      obtain ⟨V, hv, hf⟩ := add_reference d (refs b) (-1) (h b)
      refine ⟨W ++ V, by simp only [List.length_append]; omega, ?_⟩
      intro v
      rw [runShears_append]
      constructor
      · rw [(hf _).1, (he v).1,
          readCoord_congr_except d (refs b) (h b) v (runShears W v) (he v).2]
        simp only [Gate.eval, one_mul, neg_mul]
        ring
      · intro i hi
        rw [(hf _).2 i hi, (he v).2 i hi]

end ExactFourier

namespace ExactFourier

theorem Program.dirtyEval_input {n k : ℕ} (p : Program n k)
    (x : Fin n → ℂ) (z : Fin k → ℂ) (i : Fin (n + 1)) :
    p.dirtyEval x z (Fin.castAdd k i) = (Fin.snoc x 0 : Fin (n + 1) → ℂ) i := by
  induction p with
  | nil => simp [Program.dirtyEval]
  | @step k p g ih =>
      change (Fin.snoc (p.dirtyEval x (Fin.init z)) _ : Fin (n + 1 + k + 1) → ℂ)
        (Fin.castSucc (Fin.castAdd k i)) = _
      rw [Fin.snoc_castSucc, ih]

theorem Program.dirtyEval_available {n k : ℕ} (p : Program n k)
    (x : Fin n → ℂ) (z : Fin k → ℂ) :
    p.dirtyEval x z = available x (p.dirtyScratch x z) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [available, Program.dirtyEval_input]
  · simp [available, Program.dirtyScratch]

theorem read_referenceMap {ι : Type*} {n k : ℕ} (enabled : Bool)
    (xs : Fin n → ι) (zs : Fin k → ι) (v : ι → ℂ) :
    (fun a => readCoord (referenceMap enabled xs zs a) v) =
      available (replayInputs enabled xs v) (v ∘ zs) := by
  funext a
  refine Fin.addCases (fun i => ?_) (fun j => ?_) a
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [referenceMap, available, readCoord]
    · cases enabled <;> simp [referenceMap, available, replayInputs, readCoord]
  · simp [referenceMap, available, readCoord]

theorem referenceMap_avoids {ι : Type*} {n k : ℕ} (enabled : Bool)
    (xs : Fin n → ι) (zs : Fin k → ι) (d : ι)
    (hx : ∀ i, d ≠ xs i) (hz : ∀ j, d ≠ zs j) :
    ∀ a j, referenceMap enabled xs zs a = some j → d ≠ j := by
  intro a
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [referenceMap]
    · cases enabled <;> simp [referenceMap, hx]
  · simpa [referenceMap] using hz i

/-- The full forward-sweep construction, with one coordinate per gate and NO zero
register. Its exact semantic statement is uniform in arbitrary dirty initial values. -/
theorem Program.dirtySweep_exists {ι : Type*} {n k : ℕ} (p : Program n k)
    (enabled : Bool) (xs : Fin n → ι) (zs : Fin k → ι)
    (hz : Function.Injective zs) (hxz : ∀ i j, xs i ≠ zs j) :
    ∃ W : List (Shear ι), W.length ≤ 2 * k ∧ ∀ v : ι → ℂ,
      (∀ j, runShears W v (zs j) =
        p.dirtyScratch (replayInputs enabled xs v) (v ∘ zs) j) ∧
      (∀ r, (∀ j, r ≠ zs j) → runShears W v r = v r) := by
  classical
  induction p with
  | nil =>
      refine ⟨[], by simp, ?_⟩
      intro v
      exact ⟨fun j => Fin.elim0 j, fun _ _ => rfl⟩
  | @step k p g ih =>
      let zs' : Fin k → ι := fun j => zs j.castSucc
      have hzi : Function.Injective zs' := hz.comp (Fin.castSucc_injective k)
      have hxzi : ∀ i j, xs i ≠ zs' j := fun i j => hxz i j.castSucc
      obtain ⟨W, hW, hWe⟩ := ih zs' hzi hxzi
      let d := zs (Fin.last k)
      have hdold : ∀ j, d ≠ zs' j := by
        intro j he
        have := hz he
        have hv := congrArg Fin.val this
        simp only [Fin.val_last, Fin.val_castSucc] at hv
        omega
      have hdx : ∀ i, d ≠ xs i := fun i => (hxz i (Fin.last k)).symm
      obtain ⟨V, hV, hVe⟩ := add_gate d (referenceMap enabled xs zs')
        (referenceMap_avoids enabled xs zs' d hdx hdold) g
      refine ⟨W ++ V, by simp only [List.length_append]; omega, ?_⟩
      intro v
      have hsrc : replayInputs enabled xs (runShears W v) = replayInputs enabled xs v := by
        funext i
        simp only [replayInputs]
        congr 1
        exact (hWe v).2 (xs i) (hxzi i)
      have hscratch : (runShears W v) ∘ zs' =
          p.dirtyScratch (replayInputs enabled xs v) (v ∘ zs') := by
        funext j
        exact (hWe v).1 j
      constructor
      · intro j
        refine Fin.lastCases ?_ (fun j => ?_) j
        · rw [runShears_append, (hVe _).1, (hWe v).2 d hdold,
            Program.dirtyScratch_step_last]
          rw [read_referenceMap, hsrc, hscratch, ← Program.dirtyEval_available]
          rfl
        · rw [runShears_append, (hVe _).2 (zs j.castSucc) (hdold j).symm,
            (hWe v).1 j, Program.dirtyScratch_step_cast]
          rfl
      · intro r hr
        rw [runShears_append, (hVe _).2 r (hr (Fin.last k))]
        exact (hWe v).2 r (fun j => hr j.castSucc)

end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.Prices
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier

/-- Lifting an in-place word to disjoint targets adds no auxiliary coordinates. -/
theorem Shear.act_sumInl {ι κ : Type*} (s : Shear ι) (v : ι → ℂ) (y : κ → ℂ) :
    Shear.act (s.sumInl κ) (Sum.elim v y) = Sum.elim (s.act v) y := by
  classical
  funext a
  cases a <;> simp [Shear.act, Matrix.TransvectionStruct.sumInl]

theorem runShears_sumInl {ι κ : Type*} (W : List (Shear ι)) (v : ι → ℂ) (y : κ → ℂ) :
    runShears (W.map (fun s => s.sumInl κ)) (Sum.elim v y) =
      Sum.elim (runShears W v) y := by
  induction W generalizing v with
  | nil => rfl
  | cons s W ih =>
      simp only [List.map_cons, runShears_cons, Shear.act_sumInl, ih]

theorem Program.memorySweep_exists {n k : ℕ} (p : Program n k) (enabled : Bool) :
    ∃ W : List (Shear (Fin n ⊕ Fin k)), W.length ≤ 2 * k ∧
      ∀ (x : Fin n → ℂ) (z : Fin k → ℂ),
        runShears W (Sum.elim x z) =
          Sum.elim x (p.dirtyScratch (if enabled then x else 0) z) := by
  obtain ⟨W, hW, he⟩ := p.dirtySweep_exists enabled Sum.inl Sum.inr
    (fun _ _ h => Sum.inr.inj h) (by intros; simp)
  refine ⟨W, hW, ?_⟩
  intro x z
  funext r
  cases r with
  | inl i => simpa using (he (Sum.elim x z)).2 (Sum.inl i) (by intros; simp)
  | inr j =>
      have hi := (he (Sum.elim x z)).1 j
      convert hi using 1
      cases enabled <;> rfl

open Classical in
/-- The designated outputs are individual reads, not uncharged arbitrary linear maps. -/
theorem broadcast_subset_exists {ι κ : Type*} (S : Finset κ) (refs : κ → Option ι) :
    ∃ W : List (Shear (ι ⊕ κ)), W.length ≤ S.card ∧
      ∀ (v : ι → ℂ) (y : κ → ℂ),
        runShears W (Sum.elim v y) =
          Sum.elim v (fun j => y j + if j ∈ S then readCoord (refs j) v else 0) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      refine ⟨[], by simp, ?_⟩
      intros
      simp
  | @insert j S hj ih =>
      obtain ⟨W, hW, hWe⟩ := ih
      obtain ⟨V, hV, hVe⟩ := add_reference (Sum.inr j) ((refs j).map Sum.inl) 1
        (by intro r hr; cases h : refs j <;> simp [h] at hr
            subst r; simp)
      refine ⟨W ++ V, by simp only [List.length_append, Finset.card_insert_of_notMem hj]; omega,
        ?_⟩
      intro v y
      rw [runShears_append, hWe]
      funext r
      cases r with
      | inl i =>
          simpa using (hVe (Sum.elim v
            (fun k => y k + if k ∈ S then readCoord (refs k) v else 0))).2 (Sum.inl i)
              (by simp)
      | inr k =>
          by_cases hkj : k = j
          · subst k
            rw [(hVe _).1]
            cases h : refs j <;> simp [h, readCoord, hj]
          · rw [(hVe _).2 (Sum.inr k) (by simp [hkj])]
            simp [hkj]

theorem broadcast_exists {ι κ : Type*} [Fintype κ] (refs : κ → Option ι) :
    ∃ W : List (Shear (ι ⊕ κ)), W.length ≤ Fintype.card κ ∧
      ∀ (v : ι → ℂ) (y : κ → ℂ),
        runShears W (Sum.elim v y) = Sum.elim v (fun j => y j + readCoord (refs j) v) := by
  classical
  simpa using broadcast_subset_exists Finset.univ refs

/-- Inverting the output-read word subtracts exactly the same reads. -/
theorem broadcast_reverse {ι κ : Type*} (W : List (Shear (ι ⊕ κ)))
    (R : (ι → ℂ) → κ → ℂ)
    (hW : ∀ v y, runShears W (Sum.elim v y) = Sum.elim v (fun j => y j + R v j))
    (v : ι → ℂ) (y : κ → ℂ) :
    runShears (reverseShears W) (Sum.elim v y) =
      Sum.elim v (fun j => y j - R v j) := by
  have h := runShears_reverse W (Sum.elim v (fun j => y j - R v j))
  rw [hW] at h
  simpa using h

end ExactFourier

namespace ExactFourier

/-- Forward/read/reverse on arbitrary memory. This is a word identity, not an
assumption that dirty scratch starts at zero. -/
theorem replay_readout {ι κ : Type*} (W : List (Shear ι))
    (B : List (Shear (ι ⊕ κ))) (R : (ι → ℂ) → κ → ℂ)
    (hB : ∀ v y, runShears B (Sum.elim v y) = Sum.elim v (fun j => y j + R v j))
    (v : ι → ℂ) (y : κ → ℂ) :
    runShears ((W.map (fun s => s.sumInl κ)) ++ B ++
        reverseShears (W.map (fun s => s.sumInl κ))) (Sum.elim v y) =
      Sum.elim v (fun j => y j + R (runShears W v) j) := by
  simp only [runShears_append, runShears_sumInl, hB]
  have h := runShears_reverse (W.map (fun s => s.sumInl κ))
    (Sum.elim v (fun j => y j + R (runShears W v) j))
  rw [runShears_sumInl] at h
  exact h

theorem dirty_coordinate_replay_count {n a : ℕ} (C : LinearDAG n a) :
    ∃ W : List (Shear ((Fin n ⊕ Fin C.size) ⊕ Fin a)),
      W.length ≤ 8 * C.size + 2 * a ∧
      ∀ (x : Fin n → ℂ) (y : Fin a → ℂ) (z : Fin C.size → ℂ),
        runShears W (Sum.elim (Sum.elim x z) y) =
          Sum.elim (Sum.elim x z) (fun j => y j + C.eval x j) := by
  classical
  let mem := Fin n ⊕ Fin C.size
  let refs (enabled : Bool) : Fin a → Option mem := fun j =>
    referenceMap enabled Sum.inl Sum.inr (C.outputs j)
  let R (enabled : Bool) (v : mem → ℂ) (j : Fin a) := readCoord (refs enabled j) v
  obtain ⟨W, hW, hWe⟩ := C.program.memorySweep_exists true
  obtain ⟨V, hV, hVe⟩ := C.program.memorySweep_exists false
  obtain ⟨B, hB, hBe⟩ := broadcast_exists (refs true)
  obtain ⟨D, hD, hDe⟩ := broadcast_exists (refs false)
  let W' := W.map (fun s => s.sumInl (Fin a))
  let V' := V.map (fun s => s.sumInl (Fin a))
  let first := W' ++ B ++ reverseShears W'
  let second := V' ++ reverseShears D ++ reverseShears V'
  refine ⟨first ++ second, ?_, ?_⟩
  · simp only [first, second, W', V', List.length_append, List.length_map,
      reverseShears_length, Fintype.card_fin] at *
    omega
  · intro x y z
    have hR (enabled : Bool) (xs : Fin n → ℂ) (zs : Fin C.size → ℂ) (j : Fin a) :
        R enabled (Sum.elim xs zs) j =
          available (if enabled then xs else 0) zs (C.outputs j) := by
      have h := congrFun (read_referenceMap enabled
        (Sum.inl : Fin n → mem) Sum.inr (Sum.elim xs zs)) (C.outputs j)
      cases enabled <;> exact h
    have hFirst : runShears first (Sum.elim (Sum.elim x z) y) =
        Sum.elim (Sum.elim x z)
          (fun j => y j + C.program.dirtyEval x z (C.outputs j)) := by
      rw [show first = W.map (fun s => s.sumInl (Fin a)) ++ B ++
          reverseShears (W.map (fun s => s.sumInl (Fin a))) from rfl]
      rw [replay_readout W B (R true) hBe, hWe]
      simp only [↓reduceIte, hR]
      rw [← C.program.dirtyEval_available x z]
    have hDrev : ∀ v y, runShears (reverseShears D) (Sum.elim v y) =
        Sum.elim v (fun j => y j + -R false v j) := by
      intro v y
      simpa only [sub_eq_add_neg] using broadcast_reverse D (R false) hDe v y
    have hSecond (ys : Fin a → ℂ) :
        runShears second (Sum.elim (Sum.elim x z) ys) =
          Sum.elim (Sum.elim x z)
            (fun j => ys j - C.program.dirtyEval 0 z (C.outputs j)) := by
      rw [show second = V.map (fun s => s.sumInl (Fin a)) ++ reverseShears D ++
          reverseShears (V.map (fun s => s.sumInl (Fin a))) from rfl]
      rw [replay_readout V (reverseShears D) (fun v j => -R false v j) hDrev, hVe]
      simp only [Bool.false_eq_true, ↓reduceIte, hR, sub_eq_add_neg]
      rw [← C.program.dirtyEval_available 0 z]
    rw [runShears_append, hFirst, hSecond]
    congr 1
    funext j
    rw [C.program.dirtyEval_split x z]
    simp [LinearDAG.eval, add_sub_assoc]

end ExactFourier

namespace ExactFourier

/-- The operational shears above are the ordinary elementary matrices. -/
theorem Shear.act_eq_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Shear ι) (v : ι → ℂ) : s.act v = s.toMatrix.mulVec v := by
  funext i
  by_cases h : i = s.i <;> simp [Shear.act, Matrix.TransvectionStruct.toMatrix,
    Matrix.transvection, Matrix.add_mulVec, Matrix.single_mulVec, h]

theorem runShears_eq_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : List (Shear ι)) (v : ι → ℂ) : runShears W v = (shearMatrix W).mulVec v := by
  induction W generalizing v with
  | nil => simp [shearMatrix]
  | cons s W ih =>
      rw [runShears_cons, ih, Shear.act_eq_mulVec]
      simp [shearMatrix, Matrix.mulVec_mulVec]

theorem replayMatrix_mulVec {n a k : ℕ} (G : Matrix (Fin a) (Fin n) ℂ)
    (x : Fin n → ℂ) (z : Fin k → ℂ) (y : Fin a → ℂ) :
    (replayMatrix G).mulVec (Sum.elim (Sum.elim x z) y) =
      Sum.elim (Sum.elim x z) (fun j => y j + G.mulVec x j) := by
  funext r
  cases r <;> simp [replayMatrix, Matrix.fromBlocks_mulVec, Matrix.fromCols_mulVec,
    Function.comp_def, add_comm]

/-- Matrix endpoint of the dirty replay, necessary for the price and boundary laws. -/
theorem dirty_coordinate_replay_matrix {n a : ℕ} (C : LinearDAG n a)
    (G : Matrix (Fin a) (Fin n) ℂ) (hG : ∀ x, C.eval x = G.mulVec x) :
    ∃ W : List (Shear ((Fin n ⊕ Fin C.size) ⊕ Fin a)),
      W.length ≤ 8 * C.size + 2 * a ∧ shearMatrix W = replayMatrix G := by
  obtain ⟨W, hW, hWe⟩ := dirty_coordinate_replay_count C
  refine ⟨W, hW, ?_⟩
  apply Matrix.mulVec_injective
  funext v
  have hv : v = Sum.elim (Sum.elim (fun i => v (.inl (.inl i)))
      (fun i => v (.inl (.inr i)))) (fun i => v (.inr i)) := by
    funext i
    rcases i with (i | i) | i <;> rfl
  rw [hv, ← runShears_eq_mulVec, hWe, replayMatrix_mulVec, hG]

end ExactFourier

namespace ExactFourier
open scoped Kronecker

namespace MatrixPrice

theorem identity_pad (p : MatrixPrice) {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι ℂ) (hA : IsUnit A) :
    p.value (Matrix.fromBlocks A 0 0 (1 : Matrix κ κ ℂ)) = p.value A := by
  rw [p.directSum A 1 hA isUnit_one, p.one, add_zero]

/-- Diagonal conjugation varies the shear coefficient, including all complex values. -/
theorem shear_two (p : MatrixPrice) (c : ℂ) (hc : c ≠ 0) :
    p.value (Matrix.transvection (1 : Fin 2) 0 c) = 1 := by
  let d : Fin 2 → ℂ := ![1, c]
  let L := Matrix.diagonal d
  let R := Matrix.diagonal (fun i => (d i)⁻¹)
  have hd : ∀ i, d i ≠ 0 := by intro i; fin_cases i <;> simp [d, hc]
  have h : L * Matrix.transvection (1 : Fin 2) 0 (1 : ℂ) * R =
      Matrix.transvection (1 : Fin 2) 0 c := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, R, d, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transvection,
        Matrix.single, hc]
  rw [← h, p.monomial _ L R (transvection_isUnit 1 0 (by decide) 1)
    (MonomialMatrix.diagonal d hd)
    (MonomialMatrix.diagonal _ (fun i => inv_ne_zero (hd i))), p.normalized]

/-- Every coordinate shear is a single two-coordinate shear, with literal identity padding. -/
theorem transvection_le_one (p : MatrixPrice) {ι : Type} [Fintype ι] [DecidableEq ι]
    (i j : ι) (hij : i ≠ j) (c : ℂ) : p.value (Matrix.transvection i j c) ≤ 1 := by
  classical
  by_cases hc : c = 0
  · subst c
    simp
  let κ := {t : ι // t ≠ i ∧ t ≠ j}
  let t : Matrix.TransvectionStruct (Fin 2) ℂ := ⟨1, 0, by decide, c⟩
  let e := pairComplement i j hij
  have he : Matrix.reindex e e (Matrix.fromBlocks t.toMatrix 0 0 (1 : Matrix κ κ ℂ)) =
      Matrix.transvection i j c := by
    rw [← t.toMatrix_sumInl κ]
    exact ((t.sumInl κ).toMatrix_reindexEquiv e).symm
  have ht : IsUnit t.toMatrix := transvection_isUnit 1 0 (by decide) c
  have hpad : IsUnit (Matrix.fromBlocks t.toMatrix 0 0 (1 : Matrix κ κ ℂ)) :=
    Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨ht, isUnit_one⟩
  rw [← he, p.reindex e _ hpad, p.identity_pad t.toMatrix ht]
  exact le_of_eq (p.shear_two c hc)

theorem transvection_list_isUnit {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : List (Matrix.TransvectionStruct ι ℂ)) :
    IsUnit (L.map Matrix.TransvectionStruct.toMatrix).prod := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [Matrix.TransvectionStruct.det_toMatrix_prod]
  exact isUnit_one

/-- Every literal shear in an implementing word is charged. -/
theorem transvection_list_le (p : MatrixPrice) {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : List (Matrix.TransvectionStruct ι ℂ)) :
    p.value (L.map Matrix.TransvectionStruct.toMatrix).prod ≤ L.length := by
  induction L with
  | nil => simp
  | cons t L ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have ht := p.transvection_le_one t.i t.j t.hij t.c
      have hm := p.mul_le t.toMatrix (L.map Matrix.TransvectionStruct.toMatrix).prod
        (transvection_isUnit t.i t.j t.hij t.c) (transvection_list_isUnit L)
      calc
        _ ≤ p.value t.toMatrix + p.value (L.map Matrix.TransvectionStruct.toMatrix).prod := hm
        _ ≤ 1 + (L.length : ℝ) := add_le_add ht ih
        _ = (L.length : ℝ) + 1 := add_comm _ _

/-- Inverse symmetry and subadditivity control a relative transformation in both directions. -/
theorem difference_le (p : MatrixPrice) {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (hA : IsUnit A) (hB : IsUnit B) :
    |p.value B - p.value A| ≤ p.value (A⁻¹ * B) := by
  have hAi : IsUnit A⁻¹ := (Matrix.isUnit_nonsing_inv_iff).mpr hA
  have hBi : IsUnit B⁻¹ := (Matrix.isUnit_nonsing_inv_iff).mpr hB
  have hAB : A * (A⁻¹ * B) = B := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA),
      one_mul]
  have hu : IsUnit (A⁻¹ * B) := hAi.mul hB
  have hb := p.mul_le A (A⁻¹ * B) hA hu
  rw [hAB] at hb
  have ha := p.mul_le B (A⁻¹ * B)⁻¹ hB ((Matrix.isUnit_nonsing_inv_iff).mpr hu)
  have hBA : B * (A⁻¹ * B)⁻¹ = A := by
    nth_rw 1 [← hAB]
    rw [Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), mul_one]
  rw [hBA, p.inverse _ hu] at ha
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end MatrixPrice
end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.PortMatrices
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

universe fourierU1 fourierU2

section

namespace ExactFourier

theorem rectangularShear_unit {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (G : Matrix ι κ ℂ) : IsUnit (rectangularShear G) :=
  Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one, isUnit_one⟩

theorem replayMatrix_reindex {n a k : ℕ} (G : Matrix (Fin a) (Fin n) ℂ) :
    Matrix.reindex replayOrder replayOrder
      (Matrix.fromBlocks (rectangularShear G) 0 0 (1 : Matrix (Fin k) (Fin k) ℂ)) =
      replayMatrix G := by
  ext i j
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
    simp [Matrix.reindex_apply, replayOrder, rectangularShear, replayMatrix,
      Matrix.one_apply]

theorem MatrixPrice.rectangularShear_bound (p : MatrixPrice) {n a : ℕ}
    (C : LinearDAG n a) (G : Matrix (Fin a) (Fin n) ℂ)
    (hG : ∀ x, C.eval x = G.mulVec x) :
    p.value (rectangularShear G) ≤ 8 * (C.size : ℝ) + 2 * a := by
  obtain ⟨W, hW, hWe⟩ := dirty_coordinate_replay_matrix C G hG
  have hu := rectangularShear_unit G
  have hp : IsUnit (Matrix.fromBlocks (rectangularShear G) 0 0
      (1 : Matrix (Fin C.size) (Fin C.size) ℂ)) :=
    Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨hu, isUnit_one⟩
  have he : p.value (replayMatrix (k := C.size) G) = p.value (rectangularShear G) := by
    rw [← replayMatrix_reindex, p.reindex _ _ hp, p.identity_pad _ hu]
  have h := p.transvection_list_le W.reverse
  rw [List.map_reverse] at h
  change p.value (shearMatrix W) ≤ (W.reverse.length : ℝ) at h
  rw [hWe, he] at h
  simp only [List.length_reverse] at h
  have hn : (W.length : ℝ) ≤ (8 * C.size + 2 * a : ℕ) := by exact_mod_cast hW
  push_cast at hn
  exact h.trans hn

end ExactFourier

namespace ExactFourier





theorem MatrixPrice.rectangularShear_neg (p : MatrixPrice) {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (G : Matrix ι κ ℂ) :
    p.value (rectangularShear (-G)) = p.value (rectangularShear G) := by
  rw [← rectangularShear_inv, p.inverse _ (rectangularShear_unit G)]

theorem lowerShear_reindex {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (G : Matrix κ ι ℂ) :
    Matrix.reindex (Equiv.sumComm κ ι) (Equiv.sumComm κ ι) (rectangularShear G) =
      lowerShear G := by
  ext i j
  cases i <;> cases j <;> simp [Matrix.reindex_apply, rectangularShear, lowerShear]

theorem lowerShear_unit {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (G : Matrix κ ι ℂ) : IsUnit (lowerShear G) :=
  Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one, isUnit_one⟩

theorem MatrixPrice.lowerShear_price (p : MatrixPrice) {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (G : Matrix κ ι ℂ) :
    p.value (lowerShear G) = p.value (rectangularShear G) := by
  rw [← lowerShear_reindex, p.reindex _ _ (rectangularShear_unit G)]

theorem signedSwap_monomial {ι : Type*} [DecidableEq ι] :
    MonomialMatrix (Matrix.fromBlocks 0 (1 : Matrix ι ι ℂ) (-1) 0) := by
  refine ⟨Equiv.sumComm ι ι, Sum.elim (fun _ => -1) (fun _ => 1), ?_, ?_⟩
  · rintro (i | i) <;> norm_num
  · rintro (i | i) (j | j) <;> simp [Matrix.one_apply, neg_ite]

theorem twoWay_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℂ) (hG : IsUnit G) :
    rectangularShear G * lowerShear (-G⁻¹) * rectangularShear G =
      Matrix.fromBlocks (0 : Matrix ι ι ℂ) G (-G⁻¹) 0 := by
  have hdet := (Matrix.isUnit_iff_isUnit_det G).mp hG
  simp [rectangularShear, lowerShear, Matrix.fromBlocks_multiply,
    Matrix.mul_nonsing_inv G hdet, Matrix.nonsing_inv_mul G hdet]

/-- Necessary pre-corner price bound: both the forward and inverse circuits are charged. -/
theorem MatrixPrice.twoWay_bound (p : MatrixPrice) {ι : Type}
    [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ) (hG : IsUnit G) :
    2 * p.value G ≤ 2 * p.value (rectangularShear G) + p.value (rectangularShear G⁻¹) := by
  have hi : IsUnit G⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hG
  have hs := rectangularShear_unit G
  have hl := lowerShear_unit (-G⁻¹)
  have h1 := p.mul_le (rectangularShear G) (lowerShear (-G⁻¹)) hs hl
  have h2 := p.mul_le (rectangularShear G * lowerShear (-G⁻¹)) (rectangularShear G)
    (hs.mul hl) hs
  rw [twoWay_identity G hG] at h2
  rw [p.lowerShear_price, p.rectangularShear_neg] at h1
  have hd : IsUnit (Matrix.fromBlocks G 0 0 G⁻¹) :=
    Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨hG, hi⟩
  have he : Matrix.fromBlocks G (0 : Matrix ι ι ℂ) 0 G⁻¹ *
      Matrix.fromBlocks 0 (1 : Matrix ι ι ℂ) (-1) 0 =
      Matrix.fromBlocks (0 : Matrix ι ι ℂ) G (-G⁻¹) 0 := by
    simp [Matrix.fromBlocks_multiply]
  have hp := p.monomial (Matrix.fromBlocks G 0 0 G⁻¹) 1
    (Matrix.fromBlocks (0 : Matrix ι ι ℂ) 1 (-1) 0) hd
    MonomialMatrix.one signedSwap_monomial
  rw [one_mul, he, p.directSum G G⁻¹ hG hi, p.inverse _ hG] at hp
  rw [hp] at h2
  linarith

end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.LinearDAG
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier







end ExactFourier

namespace ExactFourier



end ExactFourier

namespace ExactFourier





end ExactFourier

namespace ExactFourier

/-- Quantitative version of the two-way pre-corner argument, with no hidden inverse
oracle: `D` is an actual charged DAG computing the inverse map. -/
theorem MatrixPrice.twoWay_DAG_bound (p : MatrixPrice) {n : ℕ}
    (G : Matrix (Fin n) (Fin n) ℂ) (hG : IsUnit G) (C D : LinearDAG n n)
    (hC : ∀ x, C.eval x = G.mulVec x) (hD : ∀ x, D.eval x = G⁻¹.mulVec x) :
    p.value G ≤ 8 * C.size + 4 * D.size + 3 * n := by
  have h := p.twoWay_bound G hG
  have h1 := p.rectangularShear_bound C G hC
  have h2 := p.rectangularShear_bound D G⁻¹ hD
  linarith

end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.TensorTools
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/-! Exact finite tensor and disjoint-block constructions for the triangular
monotonicity experiment in 05-corners:130–201. -/
namespace ExactFourier
open scoped Kronecker BigOperators
namespace TensorTools

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

 theorem pad_middle
    {ι : Type} {κ : Type} {τ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq ι] [DecidableEq κ] [DecidableEq τ] (A : Matrix ι ι ℂ) (E : Matrix ι κ ℂ) (Y : Matrix κ κ ℂ) :
    Matrix.reindex (middleEquiv (τ := τ)) middleEquiv
      (Matrix.fromBlocks (Matrix.fromBlocks A E 0 Y) 0 0 (1 : Matrix τ τ ℂ)) =
    Matrix.fromBlocks (Matrix.fromBlocks A 0 0 (1 : Matrix τ τ ℂ))
      (Matrix.fromRows E 0) 0 Y := by
  ext i j
  rcases i with (i|t)|k <;> rcases j with (j|t')|k' <;>
    simp [Matrix.reindex_apply, middleEquiv, Matrix.fromBlocks, Matrix.fromRows, Sum.elim, Matrix.one_apply]

 theorem pad_front
    {ι : Type} {κ : Type} {τ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq ι] [DecidableEq κ] [DecidableEq τ] (B : Matrix τ τ ℂ) (F : Matrix τ κ ℂ) (Z : Matrix κ κ ℂ) :
    Matrix.reindex (Equiv.sumAssoc ι τ κ).symm (Equiv.sumAssoc ι τ κ).symm
      (Matrix.fromBlocks (1 : Matrix ι ι ℂ) 0 0 (Matrix.fromBlocks B F 0 Z)) =
    Matrix.fromBlocks (Matrix.fromBlocks (1 : Matrix ι ι ℂ) 0 0 B)
      (Matrix.fromRows 0 F) 0 Z := by
  ext i j
  rcases i with (i|t)|k <;> rcases j with (j|t')|k' <;>
    simp [Matrix.reindex_apply, Matrix.fromBlocks, Matrix.fromRows, Sum.elim, Matrix.one_apply]

 theorem join_mul
    {ι : Type} {κ : Type} {τ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq ι] [DecidableEq κ] [DecidableEq τ] (A : Matrix ι ι ℂ) (B : Matrix τ τ ℂ)
    (E : Matrix ι κ ℂ) (F : Matrix τ κ ℂ) (Y Z : Matrix κ κ ℂ) :
    Matrix.fromBlocks (Matrix.fromBlocks (1 : Matrix ι ι ℂ) 0 0 B)
        (Matrix.fromRows 0 F) 0 Z *
      Matrix.fromBlocks (Matrix.fromBlocks A 0 0 (1 : Matrix τ τ ℂ))
        (Matrix.fromRows E 0) 0 Y =
    Matrix.fromBlocks (Matrix.fromBlocks A 0 0 B)
      (Matrix.fromRows E (F * Y)) 0 (Z * Y) := by
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, Matrix.one_mul, Matrix.mul_one]
  congr 1
  ext i j
  rcases i with i|t <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.fromRows, Sum.elim, Matrix.one_apply]

theorem price_join (p : MatrixPrice) (A : Matrix ι ι ℂ) (B : Matrix τ τ ℂ)
    (E : Matrix ι κ ℂ) (F : Matrix τ κ ℂ) (Y Z : Matrix κ κ ℂ)
    (hA : IsUnit A) (hB : IsUnit B) (hY : IsUnit Y) (hZ : IsUnit Z) :
    p.value (Matrix.fromBlocks (Matrix.fromBlocks A 0 0 B)
      (Matrix.fromRows E (F * Y)) 0 (Z * Y)) ≤
      p.value (Matrix.fromBlocks A E 0 Y) + p.value (Matrix.fromBlocks B F 0 Z) := by
  have hT : IsUnit (Matrix.fromBlocks A E 0 Y) :=
    Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨hA,hY⟩
  have hU : IsUnit (Matrix.fromBlocks B F 0 Z) :=
    Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨hB,hZ⟩
  have hT' : IsUnit (Matrix.fromBlocks (Matrix.fromBlocks A E 0 Y) 0 0 (1 : Matrix τ τ ℂ)) :=
    Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨hT,isUnit_one⟩
  have hU' : IsUnit (Matrix.fromBlocks (1 : Matrix ι ι ℂ) 0 0 (Matrix.fromBlocks B F 0 Z)) :=
    Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one,hU⟩
  rw [← join_mul, ← pad_middle, ← pad_front]
  calc
    _ ≤ _ := p.mul_le _ _ (unit_reindex _ _ hU') (unit_reindex _ _ hT')
    _ = _ := by rw [p.reindex _ _ hU', p.reindex _ _ hT',
      p.directSum _ _ isUnit_one hU, p.identity_pad _ hT, p.one]; ring

end TensorTools
end ExactFourier

end

section
/-! Two cell programs sharing only their persistent state space. Unlike the
triangular experiment, no invertibility of the state block is assumed. -/
namespace ExactFourier
open TensorTools
namespace CellJoin
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem join_eq
    {α : Type} {β : Type} {γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ] (X : Matrix (α ⊕ β) (α ⊕ β) ℂ) (Y : Matrix (γ ⊕ β) (γ ⊕ β) ℂ) :
    join X Y =
    Matrix.reindex (Equiv.sumAssoc α γ β).symm (Equiv.sumAssoc α γ β).symm
        (Matrix.fromBlocks (1 : Matrix α α ℂ) 0 0 Y) *
      Matrix.reindex (middleEquiv (ι := α) (κ := β) (τ := γ)) middleEquiv
        (Matrix.fromBlocks X 0 0 (1 : Matrix γ γ ℂ)) := by
  have hX : Matrix.reindex (middleEquiv (ι := α) (κ := β) (τ := γ)) middleEquiv
      (Matrix.fromBlocks X 0 0 (1 : Matrix γ γ ℂ)) =
      Matrix.fromBlocks (Matrix.fromBlocks X.toBlocks₁₁ 0 0 1)
        (Matrix.fromRows X.toBlocks₁₂ 0) (Matrix.fromCols X.toBlocks₂₁ 0) X.toBlocks₂₂ := by
    ext i j
    rcases i with (a|c)|b <;> rcases j with (a'|c')|b' <;>
      simp [Matrix.reindex_apply, middleEquiv, Matrix.fromBlocks, Matrix.fromRows,
        Matrix.fromCols, Sum.elim, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁,
        Matrix.toBlocks₂₂, Matrix.one_apply]
  have hY : Matrix.reindex (Equiv.sumAssoc α γ β).symm (Equiv.sumAssoc α γ β).symm
        (Matrix.fromBlocks (1 : Matrix α α ℂ) 0 0 Y) =
      Matrix.fromBlocks (Matrix.fromBlocks 1 0 0 Y.toBlocks₁₁)
        (Matrix.fromRows 0 Y.toBlocks₁₂) (Matrix.fromCols 0 Y.toBlocks₂₁) Y.toBlocks₂₂ := by
    ext i j
    rcases i with (a|c)|b <;> rcases j with (a'|c')|b' <;>
      simp [Matrix.reindex_apply, Matrix.fromBlocks, Matrix.fromRows,
        Matrix.fromCols, Sum.elim, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁,
        Matrix.toBlocks₂₂, Matrix.one_apply]
  rw [hX,hY]
  simp only [join, Matrix.fromBlocks_multiply]
  ext i j
  rcases i with (a|c)|b <;> rcases j with (a'|c')|b' <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks,
      Matrix.fromRows, Matrix.fromCols, Sum.elim, Matrix.one_apply]

theorem unit (X : Matrix (α ⊕ β) (α ⊕ β) ℂ) (Y : Matrix (γ ⊕ β) (γ ⊕ β) ℂ)
    (hX : IsUnit X) (hY : IsUnit Y) : IsUnit (join X Y) := by
  rw [join_eq]
  exact (unit_reindex _ _ (Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one,hY⟩)).mul
    (unit_reindex _ _ (Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨hX,isUnit_one⟩))

theorem price (p : MatrixPrice) (X : Matrix (α ⊕ β) (α ⊕ β) ℂ)
    (Y : Matrix (γ ⊕ β) (γ ⊕ β) ℂ) (hX : IsUnit X) (hY : IsUnit Y) :
    p.value (join X Y) ≤ p.value X + p.value Y := by
  have hX' : IsUnit (Matrix.fromBlocks X 0 0 (1 : Matrix γ γ ℂ)) :=
    Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨hX,isUnit_one⟩
  have hY' : IsUnit (Matrix.fromBlocks (1 : Matrix α α ℂ) 0 0 Y) :=
    Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one,hY⟩
  rw [join_eq]
  calc
    _ ≤ _ := p.mul_le _ _ (unit_reindex _ _ hY') (unit_reindex _ _ hX')
    _ = _ := by rw [p.reindex _ _ hY',p.reindex _ _ hX',
      p.directSum _ _ isUnit_one hY,p.identity_pad _ hX,p.one]; ring

end CellJoin
end ExactFourier

end

section
namespace ExactFourier.Triangular
open scoped Kronecker BigOperators
open TensorTools

variable {α β σ κ : Type} [Fintype α] [Fintype β] [Fintype σ] [Fintype κ]
  [DecidableEq α] [DecidableEq β] [DecidableEq σ] [DecidableEq κ]

 theorem lift_identity
    {α : Type} {β : Type} {σ : Type} {κ : Type} [Fintype α] [Fintype β] [Fintype σ] [Fintype κ] [DecidableEq α] [DecidableEq β] [DecidableEq σ] [DecidableEq κ] (M : Matrix α α ℂ) (E : Matrix (σ × α) κ ℂ)
    (Y : Matrix κ κ ℂ) :
    Matrix.reindex liftEquiv liftEquiv
      (Matrix.fromBlocks ((1 : Matrix σ σ ℂ) ⊗ₖ M) E 0 Y ⊗ₖ (1 : Matrix β β ℂ)) =
    Matrix.fromBlocks ((1 : Matrix (σ × β) (σ × β) ℂ) ⊗ₖ M) (oldE E) 0
      (Y ⊗ₖ (1 : Matrix β β ℂ)) := by
   ext i j
   rcases i with ⟨⟨s,b⟩,a⟩|⟨i,b⟩ <;> rcases j with ⟨⟨s',b'⟩,a'⟩|⟨j,b'⟩ <;>
     simp [Matrix.reindex_apply, liftEquiv, swapLast, Matrix.kroneckerMap_apply,
       Matrix.fromBlocks, oldE, Matrix.one_apply, mul_comm,        Prod.mk.injEq, and_comm]
   split_ifs <;> simp_all

 theorem new_identity
    {α : Type} {β : Type} {κ : Type} [Fintype α] [Fintype β] [Fintype κ] [DecidableEq α] [DecidableEq β] [DecidableEq κ] (M : Matrix α α ℂ) (C : Matrix α β ℂ) (D : Matrix β β ℂ) :
    Matrix.reindex (Equiv.prodSumDistrib κ α β) (Equiv.prodSumDistrib κ α β)
      ((1 : Matrix κ κ ℂ) ⊗ₖ Matrix.fromBlocks M C 0 D) =
    Matrix.fromBlocks ((1 : Matrix κ κ ℂ) ⊗ₖ M) ((1 : Matrix κ κ ℂ) ⊗ₖ C) 0
      ((1 : Matrix κ κ ℂ) ⊗ₖ D) := by
  ext i j
  rcases i with ⟨i,a⟩|⟨i,b⟩ <;> rcases j with ⟨j,a'⟩|⟨j,b'⟩ <;>
    simp [Matrix.reindex_apply, Matrix.kroneckerMap_apply, Matrix.fromBlocks]

 theorem merge_identity
    {α : Type} {β : Type} {σ : Type} {κ : Type} [Fintype α] [Fintype β] [Fintype σ] [Fintype κ] [DecidableEq α] [DecidableEq β] [DecidableEq σ] [DecidableEq κ] (M : Matrix α α ℂ) (C : Matrix α β ℂ) (D : Matrix β β ℂ)
    (E : Matrix (σ × α) κ ℂ) (Y : Matrix κ κ ℂ) :
    Matrix.reindex mergeEquiv mergeEquiv
      (Matrix.fromBlocks
        (Matrix.fromBlocks ((1 : Matrix (σ × β) (σ × β) ℂ) ⊗ₖ M) 0 0
          ((1 : Matrix κ κ ℂ) ⊗ₖ M))
        (Matrix.fromRows (oldE E) (((1 : Matrix κ κ ℂ) ⊗ₖ C) *
          (Y ⊗ₖ (1 : Matrix β β ℂ)))) 0
        (((1 : Matrix κ κ ℂ) ⊗ₖ D) * (Y ⊗ₖ (1 : Matrix β β ℂ)))) =
    Matrix.fromBlocks ((1 : Matrix ((σ × β) ⊕ κ) ((σ × β) ⊕ κ) ℂ) ⊗ₖ M)
      (nextE E Y C) 0 (Y ⊗ₖ D) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]
  ext i j
  rcases i with ⟨s|k,a⟩|⟨i,b⟩ <;> rcases j with ⟨s'|k',a'⟩|⟨j,b'⟩ <;>
    simp [Matrix.reindex_apply, mergeEquiv, Matrix.kroneckerMap_apply,
      Matrix.fromBlocks, Matrix.fromRows, Sum.elim, oldE, nextE, Matrix.one_apply]

 theorem next_price (p : MatrixPrice) (M : Matrix α α ℂ) (C : Matrix α β ℂ)
    (D : Matrix β β ℂ) (E : Matrix (σ × α) κ ℂ) (Y : Matrix κ κ ℂ)
    (hM : IsUnit M) (hD : IsUnit D) (hY : IsUnit Y) :
    p.value (Matrix.fromBlocks ((1 : Matrix ((σ × β) ⊕ κ) ((σ × β) ⊕ κ) ℂ) ⊗ₖ M)
       (nextE E Y C) 0 (Y ⊗ₖ D)) ≤
      Fintype.card β * p.value (Matrix.fromBlocks ((1 : Matrix σ σ ℂ) ⊗ₖ M) E 0 Y) +
      Fintype.card κ * p.value (Matrix.fromBlocks M C 0 D) := by
  have hT : IsUnit (Matrix.fromBlocks ((1 : Matrix σ σ ℂ) ⊗ₖ M) E 0 Y) :=
    Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨unit_tensor _ _ isUnit_one hM,hY⟩
  have hK : IsUnit (Matrix.fromBlocks M C 0 D) :=
    Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨hM,hD⟩
  have hh := price_join p ((1 : Matrix (σ × β) (σ × β) ℂ) ⊗ₖ M)
    ((1 : Matrix κ κ ℂ) ⊗ₖ M) (oldE E) ((1 : Matrix κ κ ℂ) ⊗ₖ C)
    (Y ⊗ₖ (1 : Matrix β β ℂ)) ((1 : Matrix κ κ ℂ) ⊗ₖ D)
    (unit_tensor _ _ isUnit_one hM) (unit_tensor _ _ isUnit_one hM)
    (unit_tensor _ _ hY isUnit_one) (unit_tensor _ _ isUnit_one hD)
  rw [← lift_identity, ← new_identity] at hh
  rw [p.reindex _ _ (unit_tensor _ _ hT isUnit_one),
    p.reindex _ _ (unit_tensor _ _ isUnit_one hK),
    p.tensor _ _ hT isUnit_one, p.tensor _ _ isUnit_one hK, p.one, p.one] at hh
  simp only [mul_zero, add_zero, zero_add] at hh
  rw [← merge_identity, p.reindex]
  · exact hh
  · apply Matrix.isUnit_fromBlocks_zero₂₁.mpr
    constructor
    · exact Matrix.isUnit_fromBlocks_zero₂₁.mpr
        ⟨unit_tensor _ _ isUnit_one hM, unit_tensor _ _ isUnit_one hM⟩
    · exact (unit_tensor _ _ isUnit_one hD).mul (unit_tensor _ _ hY isUnit_one)

end ExactFourier.Triangular

end

section
/-! Whole-row-block compression used in the proof of triangular monotonicity
(05-corners.tex:145–209). Only the block-copy index is changed; individual rows
of a spatial block are never independently mixed. -/
namespace ExactFourier.RowCompression
open scoped BigOperators

section Splitting
variable {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F]

/-- Two surjections from the same finite-dimensional domain differ by an
invertible change of domain. This is the block-copy coordinate change V. -/
theorem surjective_equiv [FiniteDimensional K E] (f g : E →ₗ[K] F)
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    ∃ e : E ≃ₗ[K] E, ∀ x, f (e x) = g x := by
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  obtain ⟨t, ht⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hg)
  have hd : Module.finrank K (LinearMap.ker g) = Module.finrank K (LinearMap.ker f) := by
    have h1 := f.finrank_range_add_finrank_ker
    have h2 := g.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hf] at h1
    rw [LinearMap.range_eq_top.mpr hg] at h2
    omega
  let a : LinearMap.ker g ≃ₗ[K] LinearMap.ker f := LinearEquiv.ofFinrankEq _ _ hd
  let e := (splitEquiv g t ht).trans
    ((LinearEquiv.prodCongr (LinearEquiv.refl K F) a).trans (splitEquiv f s hs).symm)
  refine ⟨e, ?_⟩
  intro x
  have h := congrArg Prod.fst ((splitEquiv f s hs).apply_symm_apply
    (g x, a (splitEquiv g t ht x).2))
  exact h

/-- Equality of row spaces, not an assumption of full row rank, suffices. -/
theorem range_equiv [FiniteDimensional K E] (f g : E →ₗ[K] F)
    (hfg : LinearMap.range f = LinearMap.range g) :
    ∃ e : E ≃ₗ[K] E, ∀ x, f (e x) = g x := by
  let g' : E →ₗ[K] LinearMap.range f := g.codRestrict (LinearMap.range f)
    (by intro x; rw [hfg]; exact LinearMap.mem_range_self g x)
  have hg' : Function.Surjective g' := by
    rintro ⟨y, hy⟩
    rw [hfg] at hy
    obtain ⟨x, rfl⟩ := hy
    exact ⟨x, rfl⟩
  obtain ⟨e, he⟩ := surjective_equiv f.rangeRestrict g'
    (LinearMap.range_eq_top.mp f.range_rangeRestrict) hg'
  exact ⟨e, fun x => congrArg Subtype.val (he x)⟩

end Splitting
section Matrices
variable {K α β : Type*} [Field K] [Fintype α] [DecidableEq α]

/-- The row-space equivalence as an actual invertible left multiplier. -/
theorem matrix_row_equiv (R S : Matrix α β K)
    (hRS : Submodule.span K (Set.range R) = Submodule.span K (Set.range S)) :
    ∃ V : Matrix α α K, IsUnit V ∧ V * R = S := by
  obtain ⟨e, he⟩ := range_equiv R.vecMulLinear S.vecMulLinear
    (by simpa only [range_vecMulLinear, Matrix.row] using hRS)
  let V := e.toLinearMap.toMatrixRight'
  let W := e.symm.toLinearMap.toMatrixRight'
  have hVW : V * W = 1 := by
    rw [← LinearMap.toMatrixRight'_comp]
    have h : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by ext x; simp
    rw [h, LinearMap.toMatrixRight'_id]
  have hWV : W * V = 1 := by
    rw [← LinearMap.toMatrixRight'_comp]
    have h : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by ext x; simp
    rw [h, LinearMap.toMatrixRight'_id]
  refine ⟨V, ⟨⟨V, W, hVW, hWV⟩, rfl⟩, ?_⟩
  apply Matrix.toLinearMapRight'.injective
  rw [Matrix.toLinearMapRight'_mul]
  change R.vecMulLinear.comp (LinearMap.toMatrixRight'.symm
      (LinearMap.toMatrixRight' e.toLinearMap)) = S.vecMulLinear
  rw [LinearEquiv.symm_apply_apply]
  exact LinearMap.ext he

/-- Select a sparse spanning-family basis and perform the invertible compression
on the *whole* row-block index. At most dim(β → K) rows remain. -/
theorem sparse_row_compression {γ : Type*} [Fintype β] (R : Matrix α β K)
    (Q : γ → β → K)
    (hspan : Submodule.span K (Set.range R) = Submodule.span K (Set.range Q)) :
    ∃ V : Matrix α α K, IsUnit V ∧ ∃ I : Finset α,
      I.card ≤ Fintype.card β ∧
      (∀ i, i ∉ I → (V*R) i = 0) ∧
      (∀ i ∈ I, ∃ g, (V*R) i = Q g) := by
  classical
  obtain ⟨t, htQ, htcard, htspan, hti⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn K (Set.range Q)
  have hta : Fintype.card t ≤ Fintype.card α := by
    rw [Fintype.card_coe, htcard, ← hspan]
    exact finrank_range_le_card R
  have htb : t.card ≤ Fintype.card β := by
    rw [htcard]
    simpa using (Submodule.finrank_le (Submodule.span K (Set.range Q)))
  let e : t ↪ α := Classical.choice (Function.Embedding.nonempty_of_card_le hta)
  let S : Matrix α β K := fun i => if h : ∃ b : t, e b = i then (h.choose : β → K) else 0
  have hSe (b : t) : S (e b) = b := by
    dsimp only [S]
    have hb : ∃ c : t, e c = e b := ⟨b,rfl⟩
    rw [dite_eq_left hb]
    exact congrArg Subtype.val (e.injective hb.choose_spec)
  have hspanS : Submodule.span K (Set.range S) = Submodule.span K (t : Set (β → K)) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      dsimp only [S]
      split_ifs with hi
      · exact Submodule.subset_span hi.choose.property
      · exact Submodule.zero_mem _
    · apply Submodule.span_le.mpr
      intro b hb
      exact Submodule.subset_span ⟨e ⟨b,hb⟩, hSe ⟨b,hb⟩⟩
  have hRS : Submodule.span K (Set.range R) = Submodule.span K (Set.range S) := by
    rw [hspanS, htspan, hspan]
  obtain ⟨V,hV,hVS⟩ := matrix_row_equiv R S hRS
  let I := Finset.univ.map e
  refine ⟨V,hV,I, ?_, ?_, ?_⟩
  · simpa [I] using htb
  · intro i hi
    rw [hVS]

    dsimp [S]
    apply dite_eq_right
    simpa [I] using hi
  · intro i hi
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hi
    have hbQ := htQ b.property
    obtain ⟨g,hg⟩ := hbQ
    refine ⟨g, ?_⟩
    rw [hVS, hSe, hg]

end Matrices
end ExactFourier.RowCompression

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.SparseShear
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/-! Sparse whole-block cancellations in triangular monotonicity. -/
namespace ExactFourier
open scoped BigOperators

namespace MatrixPrice
variable (p : MatrixPrice)
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem rectangularShear_add_le (G H : Matrix ι κ ℂ) :
    p.value (rectangularShear (G+H)) ≤
      p.value (rectangularShear G) + p.value (rectangularShear H) := by
  rw [← rectangularShear_mul]
  exact p.mul_le _ _ (rectangularShear_unit G) (rectangularShear_unit H)

theorem rectangularShear_single
    {ι : Type} {κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (i : ι) (j : κ) (c : ℂ) :
    rectangularShear (Matrix.single i j c) =
      Matrix.transvection (Sum.inl i) (Sum.inr j) c := by
  ext a b
  cases a <;> cases b <;>
    simp [rectangularShear, Matrix.transvection, Matrix.single, Matrix.one_apply]

theorem rectangularShear_sum_le {α : Type*} (s : Finset α) (G : α → Matrix ι κ ℂ) :
    p.value (rectangularShear (∑ i ∈ s, G i)) ≤
      ∑ i ∈ s, p.value (rectangularShear (G i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rectangularShear]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (p.rectangularShear_add_le (G a) (∑ i ∈ s, G i)).trans (add_le_add le_rfl ih)

/-- A rectangular shear costs at most one per nonzero matrix entry. -/
theorem rectangularShear_sparse (G : Matrix ι κ ℂ) :
    p.value (rectangularShear G) ≤
      ((Finset.univ.filter fun ij : ι × κ => G ij.1 ij.2 ≠ 0).card : ℝ) := by
  classical
  let S := Finset.univ.filter fun ij : ι × κ => G ij.1 ij.2 ≠ 0
  have hsum : (∑ ij ∈ S, Matrix.single ij.1 ij.2 (G ij.1 ij.2)) = G := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single (i,j)]
    · simp
    · intro b hb hne
      by_cases hi : i=b.1
      · have hj : j≠b.2 := by intro hj; exact hne (Prod.ext hi.symm hj.symm)
        simp [hj, eq_comm]
      · simp [hi, eq_comm]
    · intro hn
      have hz : G i j = 0 := by simpa [S] using hn
      simp [hz]
  calc
    p.value (rectangularShear G) = p.value (rectangularShear (∑ ij ∈ S, Matrix.single ij.1 ij.2 (G ij.1 ij.2))) := by rw [hsum]
    _ ≤ ∑ ij ∈ S, p.value (rectangularShear (Matrix.single ij.1 ij.2 (G ij.1 ij.2))) :=
      p.rectangularShear_sum_le S _
    _ ≤ ∑ _ij ∈ S, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro ij hij
      rw [rectangularShear_single]
      exact p.transvection_le_one _ _ (by simp) _
    _ = _ := by simp [S]

end MatrixPrice
end ExactFourier

end

section
/-! Normalized whole-row-block tensor recursion and its sparse generators.
The change of basis acts only on the call index, as in corner:eq:actual-row-block. -/
namespace ExactFourier.Triangular
open scoped Kronecker BigOperators
open TensorTools
variable {α β σ κ : Type} [Fintype α] [Fintype β] [Fintype σ] [Fintype κ]
  [DecidableEq α] [DecidableEq β] [DecidableEq σ] [DecidableEq κ]

theorem liftRows_mul
    {α : Type} {β : Type} {σ : Type} {κ : Type} [Fintype α] [Fintype β] [Fintype σ] [Fintype κ] [DecidableEq α] [DecidableEq β] [DecidableEq σ] [DecidableEq κ] (V : Matrix σ σ ℂ) (B : Matrix β β ℂ)
    (R : Matrix σ (α × κ) ℂ) (H : Matrix β β ℂ) :
    (V ⊗ₖ B) * liftRows R H = liftRows (V * R) (B * H) := by
  ext i j
  change (∑ x : σ × β, (V i.1 x.1 * B i.2 x.2) *
    (R x.1 (j.1,j.2.1) * H x.2 j.2.2)) =
    (∑ s, V i.1 s * R s (j.1,j.2.1)) * (∑ b, B i.2 b * H b j.2.2)
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  ring

theorem nextRows_change (V : Matrix σ σ ℂ) (D : Matrix β β ℂ)
    (R : Matrix σ (α × κ) ℂ) (T : Matrix α β ℂ) (hD : IsUnit D) :
    Matrix.fromBlocks (V ⊗ₖ D) 0 0 (1 : Matrix κ κ ℂ) * nextRows R T D⁻¹ =
      nextRows (V * R) T 1 := by
  simp only [nextRows, Matrix.fromBlocks_mul_fromRows, Matrix.zero_mul, Matrix.one_mul,
    add_zero, zero_add, liftRows_mul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det D).mp hD)]

theorem flat_next_normalized
    {α : Type} {β : Type} {σ : Type} {κ : Type} [Fintype α] [Fintype β] [Fintype σ] [Fintype κ] [DecidableEq α] [DecidableEq β] [DecidableEq σ] [DecidableEq κ] (E : Matrix (σ × α) κ ℂ) (Y : Matrix κ κ ℂ)
    (C : Matrix α β ℂ) (D : Matrix β β ℂ) (hY : IsUnit Y) :
    flat (nextE E Y C * (Y ⊗ₖ D)⁻¹) =
      nextRows (flat (E * Y⁻¹)) (C * D⁻¹) D⁻¹ := by
  rw [Matrix.inv_kronecker]
  ext i j
  rcases i with ⟨s,b⟩|i
  · change (∑ x : κ × β, (E (s,j.1) x.1 * (1 : Matrix β β ℂ) b x.2) *
          (Y⁻¹ x.1 j.2.1 * D⁻¹ x.2 j.2.2)) =
        (∑ x : κ, E (s,j.1) x * Y⁻¹ x j.2.1) * D⁻¹ b j.2.2
    simp [Fintype.sum_prod_type, Matrix.one_apply, ← mul_assoc, Finset.sum_mul]
  · change ∑ x : κ × β, (Y i x.1 * C j.1 x.2) * (Y⁻¹ x.1 j.2.1 * D⁻¹ x.2 j.2.2) = _
    have hh : (Y ⊗ₖ C) * (Y⁻¹ ⊗ₖ D⁻¹) = (1 : Matrix κ κ ℂ) ⊗ₖ (C * D⁻¹) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det Y).mp hY)]
    exact congrFun (congrFun hh (i,j.1)) j.2

/-- Ordinary matrix row spaces are unchanged by an invertible row multiplier. -/
theorem span_rows_unit_mul {δ : Type} (V : Matrix σ σ ℂ) (R : Matrix σ δ ℂ)
    (hV : IsUnit V) :
    Submodule.span ℂ (Set.range (V * R)) = Submodule.span ℂ (Set.range R) := by
  have le_mul (W : Matrix σ σ ℂ) (S : Matrix σ δ ℂ) :
      Submodule.span ℂ (Set.range (W * S)) ≤ Submodule.span ℂ (Set.range S) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hh : (W * S) i = ∑ j, W i j • S j := by ext j; simp [Matrix.mul_apply]
    rw [hh]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  apply le_antisymm (le_mul V R)
  have hh := le_mul V⁻¹ (V * R)
  rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det V).mp hV),
    Matrix.one_mul] at hh

theorem nnz_lift_one
    {α : Type} {β : Type} {σ : Type} {κ : Type} [Fintype α] [Fintype β] [Fintype σ] [Fintype κ] [DecidableEq α] [DecidableEq β] [DecidableEq σ] [DecidableEq κ] (Q : Matrix σ (α × κ) ℂ) (s : σ) (b : β) :
    nnz (liftRows Q (1 : Matrix β β ℂ) (s,b)) ≤ nnz (Q s) := by
  classical
  apply Finset.card_le_card_of_injOn (fun j : α × (κ × β) => (j.1,j.2.1))
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact (mul_ne_zero_iff.mp hj).1
  · intro j hj l hl h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj hl
    have hjb : j.2.2 = b := by
      have hn : (1 : Matrix β β ℂ) b j.2.2 ≠ 0 := (mul_ne_zero_iff.mp hj).2
      simpa [Matrix.one_apply, eq_comm] using hn
    have hlb : l.2.2 = b := by
      have hn : (1 : Matrix β β ℂ) b l.2.2 ≠ 0 := (mul_ne_zero_iff.mp hl).2
      simpa [Matrix.one_apply, eq_comm] using hn
    exact Prod.ext (congrArg (fun z : α × κ => z.1) h) (Prod.ext (congrArg (fun z : α × κ => z.2) h) (hjb.trans hlb.symm))

theorem nnz_fresh
    {α : Type} {β : Type} {κ : Type} [Fintype α] [Fintype β] [Fintype κ] [DecidableEq α] [DecidableEq β] [DecidableEq κ] (T : Matrix α β ℂ) (i : κ) :
    nnz (freshRows T i) ≤ Fintype.card α * Fintype.card β := by
  classical
  rw [← Fintype.card_prod]
  apply Finset.card_le_card_of_injOn (t := Finset.univ) (fun j : α × (κ × β) => (j.1,j.2.2))
  · intro j hj; exact Finset.mem_univ _
  · intro j hj l hl h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj hl
    have hji : j.2.1 = i := by
      have hn : (1 : Matrix κ κ ℂ) i j.2.1 ≠ 0 := (mul_ne_zero_iff.mp hj).1
      simpa [Matrix.one_apply, eq_comm] using hn
    have hli : l.2.1 = i := by
      have hn : (1 : Matrix κ κ ℂ) i l.2.1 ≠ 0 := (mul_ne_zero_iff.mp hl).1
      simpa [Matrix.one_apply, eq_comm] using hn
    exact Prod.ext (congrArg (fun z : α × β => z.1) h) (Prod.ext (hji.trans hli.symm) (congrArg (fun z : α × β => z.2) h))

theorem nnz_nextRows (Q : Matrix σ (α × κ) ℂ) (T : Matrix α β ℂ)
    (hQ : ∀ s, nnz (Q s) ≤ Fintype.card α * Fintype.card β) :
    ∀ s, nnz (nextRows Q T (1 : Matrix β β ℂ) s) ≤ Fintype.card α * Fintype.card β := by
  rintro (⟨s,b⟩|i)
  · exact (nnz_lift_one Q s b).trans (hQ s)
  · exact nnz_fresh T i

end ExactFourier.Triangular

end

section
namespace ExactFourier.Triangular
open scoped Kronecker BigOperators
open TensorTools

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem tensorPower_unit (D : Matrix β β ℂ) (hD : IsUnit D) (k : ℕ) :
    IsUnit (tensorPower D k) := by
  induction k with
  | zero => exact isUnit_one
  | succ k ih => exact unit_tensor _ _ ih hD

theorem rowBasis_unit (D : Matrix β β ℂ) (hD : IsUnit D) (k : ℕ) :
    IsUnit (rowBasis D k) := by
  induction k with
  | zero => exact isUnit_one
  | succ k ih => exact Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨unit_tensor _ _ ih hD,isUnit_one⟩

theorem rowBasis_normalizes (C : Matrix α β ℂ) (D : Matrix β β ℂ)
    (hD : IsUnit D) (k : ℕ) :
    rowBasis D k * flat (contamination C D k * (tensorPower D k)⁻¹) = generators C D k := by
  induction k with
  | zero => ext i j; exact PEmpty.elim i
  | succ k ih =>
    change Matrix.fromBlocks (rowBasis D k ⊗ₖ D) 0 0 1 *
      flat (nextE (contamination C D k) (tensorPower D k) C * (tensorPower D k ⊗ₖ D)⁻¹) = _
    rw [flat_next_normalized _ _ _ _ (tensorPower_unit D hD k), nextRows_change _ _ _ _ hD, ih]
    rfl

theorem generators_sparse (C : Matrix α β ℂ) (D : Matrix β β ℂ) (k : ℕ) :
    ∀ i, nnz (generators C D k i) ≤ Fintype.card α * Fintype.card β := by
  induction k with
  | zero => intro i; exact PEmpty.elim i
  | succ k ih => exact nnz_nextRows _ _ ih

theorem tensorPower_price (p : MatrixPrice) (D : Matrix β β ℂ) (hD : IsUnit D) (k : ℕ) :
    p.value (tensorPower D k) = Fintype.card (Calls β k) * p.value D := by
  induction k with
  | zero => simp [tensorPower]
  | succ k ih =>
    rw [tensorPower, p.tensor _ _ (tensorPower_unit D hD k) hD, ih, calls_card_succ]
    push_cast
    ring

theorem experiment_price (p : MatrixPrice) (M : Matrix α α ℂ) (C : Matrix α β ℂ)
    (D : Matrix β β ℂ) (hM : IsUnit M) (hD : IsUnit D) (k : ℕ) :
    p.value (Matrix.fromBlocks ((1 : Matrix (Calls β k) (Calls β k) ℂ) ⊗ₖ M)
      (contamination C D k) 0 (tensorPower D k)) ≤
      Fintype.card (Calls β k) * p.value (Matrix.fromBlocks M C 0 D) := by
  induction k with
  | zero =>
    have h : ((1 : Matrix (Calls β 0) (Calls β 0) ℂ) ⊗ₖ M) = 1 := by
      ext i j; exact PEmpty.elim i.1
    simp only [contamination, tensorPower, h]
    rw [p.directSum _ _ isUnit_one isUnit_one, p.one, p.one]
    norm_num
  | succ k ih =>
    calc
      _ ≤ Fintype.card β * p.value (Matrix.fromBlocks ((1 : Matrix (Calls β k) (Calls β k) ℂ) ⊗ₖ M)
            (contamination C D k) 0 (tensorPower D k)) +
          Fintype.card (Bottom β k) * p.value (Matrix.fromBlocks M C 0 D) :=
        next_price p M C D _ _ hM hD (tensorPower_unit D hD k)
      _ ≤ Fintype.card β * (Fintype.card (Calls β k) * p.value (Matrix.fromBlocks M C 0 D)) +
          Fintype.card (Bottom β k) * p.value (Matrix.fromBlocks M C 0 D) :=
        add_le_add (mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _)) le_rfl
      _ = _ := by rw [calls_card_succ]; push_cast; ring

end ExactFourier.Triangular

end

section
namespace ExactFourier.Triangular
open scoped Kronecker BigOperators
open TensorTools
variable {α σ κ : Type} [Fintype α] [Fintype σ] [Fintype κ]
  [DecidableEq α] [DecidableEq σ] [DecidableEq κ]

theorem flat_left
    {α : Type} {σ : Type} {κ : Type} [Fintype α] [Fintype σ] [Fintype κ] [DecidableEq α] [DecidableEq σ] [DecidableEq κ] (V : Matrix σ σ ℂ) (E : Matrix (σ × α) κ ℂ) :
    flat ((V ⊗ₖ (1 : Matrix α α ℂ)) * E) = V * flat E := by
  ext s j
  simp [flat, Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem nnz_flat
    {α : Type} {σ : Type} {κ : Type} [Fintype α] [Fintype σ] [Fintype κ] [DecidableEq α] [DecidableEq σ] [DecidableEq κ] (E : Matrix (σ × α) κ ℂ) :
    nnz (fun ij : (σ × α) × κ => E ij.1 ij.2) = ∑ s, nnz (flat E s) := by
  change nnz (fun ij : (σ × α) × κ => E ij.1 ij.2) =
    ∑ s, nnz (fun j : α × κ => E (s,j.1) j.2)
  change (σ × α) → κ → ℂ at E
  simp only [nnz, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]

theorem nnz_selected_le
    {σ : Type} [Fintype σ] [DecidableEq σ] {δ : Type} [Fintype δ] (R : Matrix σ δ ℂ)
    (I : Finset σ) (B : ℕ) (hzero : ∀ i, i ∉ I → R i = 0)
    (hB : ∀ i ∈ I, nnz (R i) ≤ B) :
    ∑ i, nnz (R i) ≤ I.card * B := by
  classical
  calc
    _ = ∑ i ∈ I, nnz (R i) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ I)
      intro i hi hn
      simp [hzero i hn, nnz]
    _ ≤ ∑ _i ∈ I, B := Finset.sum_le_sum hB
    _ = _ := by simp

theorem cancellation_identity (M : Matrix α α ℂ) (E : Matrix (σ × α) κ ℂ)
    (Y : Matrix κ κ ℂ) (V : Matrix σ σ ℂ) (hY : IsUnit Y) :
    rectangularShear (-((V ⊗ₖ (1 : Matrix α α ℂ)) * (E * Y⁻¹))) *
      Matrix.fromBlocks (V ⊗ₖ (1 : Matrix α α ℂ)) 0 0 (1 : Matrix κ κ ℂ) *
      Matrix.fromBlocks ((1 : Matrix σ σ ℂ) ⊗ₖ M) E 0 Y =
      Matrix.fromBlocks (V ⊗ₖ M) 0 0 Y := by
  simp only [rectangularShear, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  congr 1
  rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det Y).mp hY), Matrix.mul_one]
  exact add_neg_cancel _

theorem compressed_price (p : MatrixPrice) (M : Matrix α α ℂ)
    (E : Matrix (σ × α) κ ℂ) (Y : Matrix κ κ ℂ)
    (hM : IsUnit M) (hY : IsUnit Y) {γ : Type} (Q : γ → α × κ → ℂ)
    (hspan : Submodule.span ℂ (Set.range (flat (E * Y⁻¹))) = Submodule.span ℂ (Set.range Q))
    (B : ℕ) (hQ : ∀ g, nnz (Q g) ≤ B) :
    Fintype.card σ * p.value M + p.value Y ≤
      p.value (Matrix.fromBlocks ((1 : Matrix σ σ ℂ) ⊗ₖ M) E 0 Y) +
      (Fintype.card α * Fintype.card κ : ℝ) * B := by
  obtain ⟨V,hV,I,hI,hzero,hbasis⟩ := RowCompression.sparse_row_compression
    (flat (E * Y⁻¹)) Q hspan
  let G := (V ⊗ₖ (1 : Matrix α α ℂ)) * (E * Y⁻¹)
  have hGn : nnz (fun ij : (σ × α) × κ => G ij.1 ij.2) ≤ I.card * B := by
    rw [nnz_flat, flat_left]
    apply nnz_selected_le _ I B hzero
    intro i hi
    obtain ⟨g,hg⟩ := hbasis i hi
    rw [hg]
    exact hQ g
  have hG : p.value (rectangularShear G) ≤
      (Fintype.card α * Fintype.card κ : ℝ) * B := by
    have hh := p.rectangularShear_sparse G
    change p.value (rectangularShear G) ≤ (nnz (fun ij : (σ × α) × κ => G ij.1 ij.2) : ℝ) at hh
    have hc : nnz (fun ij : (σ × α) × κ => G ij.1 ij.2) ≤
        (Fintype.card α * Fintype.card κ) * B :=
      hGn.trans (Nat.mul_le_mul_right B (by simpa using hI))
    exact hh.trans (by exact_mod_cast hc)
  have hL : IsUnit (Matrix.fromBlocks (V ⊗ₖ (1 : Matrix α α ℂ)) 0 0 (1 : Matrix κ κ ℂ)) :=
    Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨unit_tensor _ _ hV isUnit_one,isUnit_one⟩
  have hT : IsUnit (Matrix.fromBlocks ((1 : Matrix σ σ ℂ) ⊗ₖ M) E 0 Y) :=
    Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨unit_tensor _ _ isUnit_one hM,hY⟩
  have hh := p.mul_le
    (rectangularShear (-G) * Matrix.fromBlocks (V ⊗ₖ (1 : Matrix α α ℂ)) 0 0 (1 : Matrix κ κ ℂ))
    (Matrix.fromBlocks ((1 : Matrix σ σ ℂ) ⊗ₖ M) E 0 Y)
    ((rectangularShear_unit _).mul hL) hT
  have hl := p.mul_le (rectangularShear (-G))
    (Matrix.fromBlocks (V ⊗ₖ (1 : Matrix α α ℂ)) 0 0 (1 : Matrix κ κ ℂ))
    (rectangularShear_unit _) hL
  rw [show rectangularShear (-G) *
      Matrix.fromBlocks (V ⊗ₖ (1 : Matrix α α ℂ)) 0 0 (1 : Matrix κ κ ℂ) *
      Matrix.fromBlocks ((1 : Matrix σ σ ℂ) ⊗ₖ M) E 0 Y =
      Matrix.fromBlocks (V ⊗ₖ M) 0 0 Y from cancellation_identity M E Y V hY,
    p.directSum _ _ (unit_tensor _ _ hV hM) hY, p.tensor _ _ hV hM] at hh
  rw [p.identity_pad _ (unit_tensor _ _ hV isUnit_one), p.tensor _ _ hV isUnit_one,
    p.one, mul_zero, add_zero, p.rectangularShear_neg] at hl
  linarith

end ExactFourier.Triangular

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.Triangular
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/-! Triangular monotonicity, 05-corners:116–209. The arbitrary block-copy basis
change is paid on both sides and cancels exactly, not estimated or assumed free. -/
namespace ExactFourier
open scoped Kronecker BigOperators
open Triangular TensorTools
namespace MatrixPrice
variable (p : MatrixPrice)
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem triangular_experiment_bound (M : Matrix α α ℂ) (C : Matrix α β ℂ)
    (D : Matrix β β ℂ) (hM : IsUnit M) (hD : IsUnit D) (k : ℕ) :
    (Fintype.card (Calls β k) : ℝ) *
        (p.value M + p.value D - p.value (Matrix.fromBlocks M C 0 D)) ≤
      (Fintype.card α : ℝ)^2 * Fintype.card β * Fintype.card (Bottom β k) := by
  have hspan : Submodule.span ℂ (Set.range (flat (contamination C D k * (Triangular.tensorPower D k)⁻¹))) =
      Submodule.span ℂ (Set.range (generators C D k)) := by
    rw [← rowBasis_normalizes C D hD k]
    exact (span_rows_unit_mul _ _ (rowBasis_unit D hD k)).symm
  have h := compressed_price p M (contamination C D k) (Triangular.tensorPower D k) hM
    (tensorPower_unit D hD k) (generators C D k) hspan
    (Fintype.card α * Fintype.card β) (generators_sparse C D k)
  rw [tensorPower_price p D hD k] at h
  have he := experiment_price p M C D hM hD k
  push_cast at h
  nlinarith

/-- The literal upper block triangular conclusion, including empty blocks. -/
theorem upper_triangular (M : Matrix α α ℂ) (C : Matrix α β ℂ)
    (D : Matrix β β ℂ) (hM : IsUnit M) (hD : IsUnit D) :
    p.value M + p.value D ≤ p.value (Matrix.fromBlocks M C 0 D) := by
  let δ := p.value M + p.value D - p.value (Matrix.fromBlocks M C 0 D)
  suffices δ ≤ 0 by dsimp [δ] at this; linarith
  by_cases hβ : Fintype.card β = 0
  · have h := p.triangular_experiment_bound M C D hM hD 1
    simpa [hβ, δ] using h
  · have hβpos : 0 < Fintype.card β := Nat.pos_of_ne_zero hβ
    have hb (k : ℕ) : (k : ℝ) * δ ≤ (Fintype.card α * Fintype.card β : ℝ)^2 := by
      have h := p.triangular_experiment_bound M C D hM hD k
      change (Fintype.card (Calls β k) : ℝ) * δ ≤ _ at h
      have hh := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (Fintype.card β) : (0 : ℝ) ≤ _)
      have hr : (Fintype.card (Calls β k) : ℝ) * Fintype.card β =
          (k : ℝ) * Fintype.card (Bottom β k) := by exact_mod_cast calls_card_relation (β := β) k
      have hrδ := congrArg (fun x : ℝ => x * δ) hr
      have ht : 0 < (Fintype.card (Bottom β k) : ℝ) := by exact_mod_cast bottom_card_pos hβpos k
      apply (mul_le_mul_iff_right₀ ht).mp
      nlinarith only [hh, hrδ]
    by_contra hn
    have hd : 0 < δ := lt_of_not_ge hn
    obtain ⟨k,hk⟩ := exists_nat_gt ((Fintype.card α * Fintype.card β : ℝ)^2 / δ)
    have hk' := (div_lt_iff₀ hd).mp hk
    exact (not_lt_of_ge (hb k)) hk'

theorem lower_triangular (M : Matrix α α ℂ) (C : Matrix β α ℂ)
    (D : Matrix β β ℂ) (hM : IsUnit M) (hD : IsUnit D) :
    p.value M + p.value D ≤ p.value (Matrix.fromBlocks M 0 C D) := by
  have hMt : IsUnit M.transpose := (Matrix.isUnit_iff_isUnit_det _).mpr
    (by simpa using (Matrix.isUnit_iff_isUnit_det _).mp hM)
  have hDt : IsUnit D.transpose := (Matrix.isUnit_iff_isUnit_det _).mpr
    (by simpa using (Matrix.isUnit_iff_isUnit_det _).mp hD)
  have h := p.upper_triangular M.transpose C.transpose D.transpose hMt hDt
  rw [p.transpose M hM, p.transpose D hD] at h
  have hK : IsUnit (Matrix.fromBlocks M 0 C D) := Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨hM,hD⟩
  have he : Matrix.fromBlocks M.transpose C.transpose 0 D.transpose =
      (Matrix.fromBlocks M 0 C D).transpose := by ext i j; cases i <;> cases j <;> rfl
  rw [he, p.transpose _ hK] at h
  exact h

end MatrixPrice
end ExactFourier

end

section
/-! Exact coefficient-basis truncation, as used in the time cascade and feedback
proof on the path to the absent finite-win main theorem. Time comes first. -/

namespace ExactFourier.CoefficientTime
open scoped BigOperators Kronecker

/-- Repeated invertible constant term makes the time coefficient matrix invertible. -/
theorem trunc_isUnit {R : Type*} [Ring R] (t : ℕ) (F : PowerSeries R)
    (hF : IsUnit (PowerSeries.constantCoeff F)) : IsUnit (truncMatrix t F) :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr hF).map (truncHom t)

theorem blockTrunc_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ℕ)
    (F : Matrix ι ι (PowerSeries ℂ))
    (hF : IsUnit (F.map PowerSeries.constantCoeff)) :
    IsUnit (blockTruncHom t F) := by
  apply IsUnit.map (f := blockTruncHom t)
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  rw [RingHom.map_det]
  exact (Matrix.isUnit_iff_isUnit_det _).mp hF

theorem coeff_mul_truncated {R : Type*} [Semiring R] {t : ℕ}
    (F G : PowerSeries R) (a : Fin t) :
    PowerSeries.coeff a.val (F*G) = ∑ k : Fin t,
      (if k.val ≤ a.val then PowerSeries.coeff (a.val-k.val) F else 0) *
        PowerSeries.coeff k.val G := by
  have ht : 0<t := Nat.zero_lt_of_lt a.isLt
  have h := congrFun (congrFun (truncMatrix_mul t F G) a) (⟨0, ht⟩ : Fin t)
  simpa only [truncMatrix, Nat.zero_le, ite_true, Nat.sub_zero, Matrix.mul_apply] using h

/-- A matrix series acts on vectors of truncated coefficients by the literal
coefficient product. This is the state-response and boundary-quotient interface. -/
theorem blocks_mul_columns {ι κ : Type*} [Fintype ι] [DecidableEq ι] (t : ℕ)
    (F : Matrix ι ι (PowerSeries ℂ)) (V : Matrix ι κ (PowerSeries ℂ)) :
    blockTruncHom t F * coefficientColumns t V = coefficientColumns t (F*V) := by
  classical
  ext a b
  simp only [Matrix.mul_apply, blockTruncHom_apply, coefficientColumns,
    Fintype.sum_prod_type, map_sum, coeff_mul_truncated _ _ a.1]
  rw [Finset.sum_comm]

theorem prefixScalar_isUnit (t T : ℕ) (f : PowerSeries ℂ)
    (hf : IsUnit (PowerSeries.constantCoeff f)) : IsUnit (prefixScalar t T f) := by
  obtain ⟨u, hu⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr hf
  subst f
  refine ⟨⟨prefixScalar t T (u : PowerSeries ℂ), prefixScalar t T (↑u⁻¹ : PowerSeries ℂ), ?_, ?_⟩, rfl⟩
  · rw [← prefixScalar_mul]; simp
  · rw [← prefixScalar_mul]; simp

/-- On an early row the partial scalar convolution is a full coefficient
convolution; on a late row it leaves the original series coefficient unchanged. -/
theorem prefix_mul_columns {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (t T : ℕ) (f : PowerSeries ℂ) (V : Matrix ι κ (PowerSeries ℂ))
    (a : Fin t × ι) (b : κ) :
    ((prefixScalar t T f ⊗ₖ (1 : Matrix ι ι ℂ)) * coefficientColumns t V) a b =
      if a.1.val < T then PowerSeries.coeff a.1.val (f * V a.2 b)
      else PowerSeries.coeff a.1.val (V a.2 b) := by
  classical
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, coefficientColumns,
    Fintype.sum_prod_type]
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases ha : a.1.val < T
  · simp only [ha, ite_true, prefixScalar]
    symm
    exact coeff_mul_truncated f (V a.2 b) a.1
  · simp only [ha, ite_false, prefixScalar, Matrix.one_apply]
    simp

theorem zero_prefix_columns_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t T : ℕ) (f : PowerSeries ℂ) (S : Matrix (Fin t × ι) (Fin t × ι) ℂ)
    (hS : ∀ a b, b.1.val < T → S a b = 0) :
    S * (prefixScalar t T f ⊗ₖ (1 : Matrix ι ι ℂ)) = S := by
  classical
  have h : S * (prefixScalar t T f ⊗ₖ (1 : Matrix ι ι ℂ)) =
      S * ((1 : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ (1 : Matrix ι ι ℂ)) := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hkT : k.1.val < T
    · rw [hS a k hkT]
      simp
    · simp [prefixScalar, hkT]
  simpa using h

end ExactFourier.CoefficientTime

end

section
namespace ExactFourier
open scoped BigOperators
open TensorTools

namespace MatrixPrice
variable (p : MatrixPrice) {α : Type} [Fintype α] [DecidableEq α]

theorem blocks_lower (t : ℕ) (F : Matrix (Fin t × α) (Fin t × α) ℂ)
    (A : Fin t → Matrix α α ℂ) (hA : ∀ i, IsUnit (A i))
    (hdiag : ∀ i a b, F (i,a) (i,b) = A i a b)
    (hbelow : ∀ i j a b, i < j → F (i,a) (j,b) = 0) :
    IsUnit F ∧ (∑ i, p.value (A i)) ≤ p.value F := by
  induction t with
  | zero =>
    have hF : F = 1 := by ext i j; exact Fin.elim0 i.1
    rw [hF, p.one]
    exact ⟨isUnit_one, by simp⟩
  | succ t ih =>
    let D : Matrix (Fin t × α) (Fin t × α) ℂ := fun i j => F (i.1.succ,i.2) (j.1.succ,j.2)
    let C : Matrix (Fin t × α) α ℂ := fun i a => F (i.1.succ,i.2) (0,a)
    obtain ⟨hD,hprice⟩ := ih D (fun i => A i.succ) (fun i => hA i.succ)
      (fun i a b => hdiag i.succ a b)
      (fun i j a b hij => hbelow i.succ j.succ a b (by simpa using hij))
    have he : Matrix.reindex (timeSplit t α) (timeSplit t α) F =
        Matrix.fromBlocks (A 0) 0 C D := by
      ext i j
      rcases i with a|⟨i,a⟩ <;> rcases j with b|⟨j,b⟩
      · exact hdiag 0 a b
      · exact hbelow 0 j.succ a b (by simp)
      · rfl
      · rfl
    have hK : IsUnit (Matrix.fromBlocks (A 0) 0 C D) :=
      Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨hA 0,hD⟩
    have hF : IsUnit F := by
      have hh : IsUnit ((Matrix.reindexAlgEquiv ℂ ℂ (timeSplit t α)) F) := by
        change IsUnit (Matrix.reindex (timeSplit t α) (timeSplit t α) F)
        rw [he]
        exact hK
      have hh' := hh.map (Matrix.reindexAlgEquiv ℂ ℂ (timeSplit t α)).symm.toMonoidHom
      change IsUnit ((Matrix.reindexAlgEquiv ℂ ℂ (timeSplit t α)).symm
        ((Matrix.reindexAlgEquiv ℂ ℂ (timeSplit t α)) F)) at hh'
      simpa only [AlgEquiv.symm_apply_apply] using hh'
    refine ⟨hF, ?_⟩
    have hb := p.lower_triangular (A 0) C D (hA 0) hD
    rw [← he, p.reindex _ _ hF] at hb
    rw [Fin.sum_univ_succ]
    linarith

theorem trunc_lower_bound (t : ℕ) (F : Matrix α α (PowerSeries ℂ))
    (hF : IsUnit (F.map PowerSeries.constantCoeff)) :
    (t : ℝ) * p.value (F.map PowerSeries.constantCoeff) ≤
      p.value (CoefficientTime.blockTruncHom t F) := by
  have h := p.blocks_lower t (CoefficientTime.blockTruncHom t F)
    (fun _ => F.map PowerSeries.constantCoeff) (fun _ => hF)
    (by intro i a b; simp [CoefficientTime.blockTruncHom_apply])
    (by intro i j a b hij; simp [CoefficientTime.blockTruncHom_apply, not_le.mpr hij])
  simpa using h.2

end MatrixPrice
end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.StreamSeries
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/-! The finite-coefficient meaning of the cell transfer H(z). The geometric
resolvent is defined coefficientwise, without assumptions on D. -/
namespace ExactFourier
open scoped BigOperators
namespace CellSeries
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem constant_transfer
    {α : Type} {β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (M : Matrix α α ℂ) (C : Matrix α β ℂ)
    (B : Matrix β α ℂ) (D : Matrix β β ℂ) :
    (transfer M C B D).map PowerSeries.constantCoeff = M := by
  ext i j
  simp [transfer, Matrix.add_apply, Matrix.smul_apply]

theorem resolvent_right_inverse (D : Matrix β β ℂ) :
    (1 - (PowerSeries.X : PowerSeries ℂ) • D.map PowerSeries.C) * resolvent D = 1 := by
  rw [sub_mul, one_mul, Matrix.smul_mul]
  ext i j n
  cases n with
  | zero => simp [Matrix.sub_apply, Matrix.smul_apply, resolvent, Matrix.one_apply]
  | succ n =>
    have hc : PowerSeries.coeff n ((D.map PowerSeries.C * resolvent D) i j) =
        (D*D^n) i j := by simp [Matrix.mul_apply, PowerSeries.coeff_C_mul]
    simp only [Matrix.sub_apply, map_sub, Matrix.smul_apply, smul_eq_mul,
      PowerSeries.coeff_succ_X_mul, coeff_resolvent, hc, ← pow_succ', sub_self]
    by_cases hij : i=j <;> simp [Matrix.one_apply, hij]

end CellSeries
end ExactFourier

end

section
/-! Literal finite cell word, one persistent state carried through t fresh data
blocks. All coordinates are allowed arbitrary initial values. -/
namespace ExactFourier
open TensorTools CoefficientTime
open scoped BigOperators
namespace CellStream
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem unit (K : Matrix (α ⊕ β) (α ⊕ β) ℂ) (hK : IsUnit K) (t : ℕ) :
    IsUnit (run K t) := by
  induction t with
  | zero => exact isUnit_one
  | succ t ih => exact unit_reindex _ _ (CellJoin.unit K (run K t) hK ih)

theorem price (p : MatrixPrice) (K : Matrix (α ⊕ β) (α ⊕ β) ℂ)
    (hK : IsUnit K) (t : ℕ) : p.value (run K t) ≤ (t : ℝ) * p.value K := by
  induction t with
  | zero => simp [run,p.one]
  | succ t ih =>
    rw [run, p.reindex _ _ (CellJoin.unit _ _ hK (unit K hK t))]
    have h := CellJoin.price p K (run K t) hK (unit K hK t)
    push_cast
    linarith

variable (M : Matrix α α ℂ) (C : Matrix α β ℂ) (B : Matrix β α ℂ) (D : Matrix β β ℂ)

theorem state_entry (t : ℕ) (i : Fin t) (a : α) (b : β) :
    run (Matrix.fromBlocks M C B D) t (Sum.inl (i,a)) (Sum.inr b) = (C*D^i.val) a b := by
  induction t generalizing b with
  | zero => exact Fin.elim0 i
  | succ t ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · rw [succ_state]
      simp_rw [ih]
      change (C*D^j.val*D) a b = (C*D^(j.val+1)) a b
      rw [Matrix.mul_assoc, pow_succ]

theorem state_block (t : ℕ) :
    (run (Matrix.fromBlocks M C B D) t).toBlocks₁₂ =
      coefficientColumns t (CellSeries.state C D) := by
  ext ⟨i,a⟩ b
  exact (state_entry M C B D t i a b).trans (CellSeries.coeff_state C D i.val a b).symm

theorem data_entry (t : ℕ) (i j : Fin t) (a b : α) :
    run (Matrix.fromBlocks M C B D) t (Sum.inl (i,a)) (Sum.inl (j,b)) =
      if j.val ≤ i.val then PowerSeries.coeff (i.val-j.val) (CellSeries.transfer M C B D a b) else 0 := by
  induction t with
  | zero => exact Fin.elim0 i
  | succ t ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j <;> simp
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp only [succ_fst, Fin.val_zero, Nat.zero_le, ite_true, Nat.sub_zero,
          Fin.val_succ, CellSeries.coeff_transfer_succ, state_entry]
        rfl
      · simpa using ih i j

theorem data_block (t : ℕ) :
    (run (Matrix.fromBlocks M C B D) t).toBlocks₁₁ =
      blockTruncHom t (CellSeries.transfer M C B D) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  exact data_entry M C B D t i j a b

end CellStream
end ExactFourier

end

section
/-! Sequential tensor-axis programs share the full data space but have disjoint
persistent state spaces. The ordering of all noncommuting factors is explicit. -/
namespace ExactFourier
open TensorTools
namespace AxisJoin
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem join_eq
    {α : Type} {β : Type} {γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ] (X : Matrix (α ⊕ β) (α ⊕ β) ℂ) (Y : Matrix (α ⊕ γ) (α ⊕ γ) ℂ) :
    join X Y =
      Matrix.reindex rightOrder rightOrder (Matrix.fromBlocks Y 0 0 (1 : Matrix β β ℂ)) *
      Matrix.reindex (Equiv.sumAssoc α β γ) (Equiv.sumAssoc α β γ)
        (Matrix.fromBlocks X 0 0 (1 : Matrix γ γ ℂ)) := by
  have hX : Matrix.reindex (Equiv.sumAssoc α β γ) (Equiv.sumAssoc α β γ)
      (Matrix.fromBlocks X 0 0 (1 : Matrix γ γ ℂ)) =
      Matrix.fromBlocks X.toBlocks₁₁ (Matrix.fromCols X.toBlocks₁₂ 0)
        (Matrix.fromRows X.toBlocks₂₁ 0) (Matrix.fromBlocks X.toBlocks₂₂ 0 0 1) := by
    ext i j
    rcases i with a|(b|c) <;> rcases j with a'|(b'|c') <;>
      simp [Matrix.reindex_apply, Matrix.fromBlocks, Matrix.fromRows,
        Matrix.fromCols, Sum.elim, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁,
        Matrix.toBlocks₂₂, Matrix.one_apply]
  have hY : Matrix.reindex (rightOrder (α := α) (β := β) (γ := γ)) rightOrder
      (Matrix.fromBlocks Y 0 0 (1 : Matrix β β ℂ)) =
      Matrix.fromBlocks Y.toBlocks₁₁ (Matrix.fromCols 0 Y.toBlocks₁₂)
        (Matrix.fromRows 0 Y.toBlocks₂₁) (Matrix.fromBlocks 1 0 0 Y.toBlocks₂₂) := by
    ext i j
    rcases i with a|(b|c) <;> rcases j with a'|(b'|c') <;>
      simp [Matrix.reindex_apply, rightOrder, middleEquiv, Matrix.fromBlocks, Matrix.fromRows,
        Matrix.fromCols, Sum.elim, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁,
        Matrix.toBlocks₂₂, Matrix.one_apply]
  rw [hX,hY]
  simp only [join, Matrix.fromBlocks_multiply]
  ext i j
  rcases i with a|(b|c) <;> rcases j with a'|(b'|c') <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks,
      Matrix.fromRows, Matrix.fromCols, Sum.elim, Matrix.one_apply]

theorem unit (X : Matrix (α ⊕ β) (α ⊕ β) ℂ) (Y : Matrix (α ⊕ γ) (α ⊕ γ) ℂ)
    (hX : IsUnit X) (hY : IsUnit Y) : IsUnit (join X Y) := by
  rw [join_eq]
  exact (unit_reindex _ _ (Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨hY,isUnit_one⟩)).mul
    (unit_reindex _ _ (Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨hX,isUnit_one⟩))

theorem price (p : MatrixPrice) (X : Matrix (α ⊕ β) (α ⊕ β) ℂ)
    (Y : Matrix (α ⊕ γ) (α ⊕ γ) ℂ) (hX : IsUnit X) (hY : IsUnit Y) :
    p.value (join X Y) ≤ p.value X + p.value Y := by
  have hX' : IsUnit (Matrix.fromBlocks X 0 0 (1 : Matrix γ γ ℂ)) :=
    Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨hX,isUnit_one⟩
  have hY' : IsUnit (Matrix.fromBlocks Y 0 0 (1 : Matrix β β ℂ)) :=
    Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨hY,isUnit_one⟩
  rw [join_eq]
  calc
    _ ≤ _ := p.mul_le _ _ (unit_reindex _ _ hY') (unit_reindex _ _ hX')
    _ = _ := by rw [p.reindex _ _ hY',p.reindex _ _ hX',
      p.identity_pad _ hY,p.identity_pad _ hX]; ring

end AxisJoin
end ExactFourier

end

section
/-! Parallel lifts of a finite stream. Time remains outermost, and no additional
coordinates are inserted. -/
namespace ExactFourier
open CoefficientTime TensorTools
open scoped Kronecker
namespace TimeLifts
variable {σ ρ α β : Type} [Fintype σ] [Fintype ρ] [Fintype α] [Fintype β]
  [DecidableEq σ] [DecidableEq ρ] [DecidableEq α] [DecidableEq β]

theorem right_unit (t : ℕ) (X : Matrix ((Fin t × σ) ⊕ ρ) ((Fin t × σ) ⊕ ρ) ℂ)
    (hX : IsUnit X) : IsUnit (right (α := α) t X) :=
  unit_reindex _ _ (unit_tensor _ _ hX isUnit_one)
theorem left_unit (t : ℕ) (X : Matrix ((Fin t × α) ⊕ β) ((Fin t × α) ⊕ β) ℂ)
    (hX : IsUnit X) : IsUnit (left (σ := σ) t X) :=
  unit_reindex _ _ (unit_tensor _ _ isUnit_one hX)
theorem right_price (p : MatrixPrice) (t : ℕ)
    (X : Matrix ((Fin t × σ) ⊕ ρ) ((Fin t × σ) ⊕ ρ) ℂ) (hX : IsUnit X) :
    p.value (right (α := α) t X) = (Fintype.card α : ℝ) * p.value X := by
  rw [right,p.reindex _ _ (unit_tensor _ _ hX isUnit_one),p.tensor _ _ hX isUnit_one,p.one]
  ring
theorem left_price (p : MatrixPrice) (t : ℕ)
    (X : Matrix ((Fin t × α) ⊕ β) ((Fin t × α) ⊕ β) ℂ) (hX : IsUnit X) :
    p.value (left (σ := σ) t X) = (Fintype.card σ : ℝ) * p.value X := by
  rw [left,p.reindex _ _ (unit_tensor _ _ isUnit_one hX),p.tensor _ _ isUnit_one hX,p.one]
  ring

theorem right_data
    {σ : Type} {ρ : Type} {α : Type} [Fintype σ] [Fintype ρ] [Fintype α] [DecidableEq σ] [DecidableEq ρ] [DecidableEq α] (t : ℕ) (X : Matrix ((Fin t × σ) ⊕ ρ) ((Fin t × σ) ⊕ ρ) ℂ)
    (H : Matrix σ σ (PowerSeries ℂ)) (hX : X.toBlocks₁₁ = blockTruncHom t H) :
    (right (α := α) t X).toBlocks₁₁ =
      blockTruncHom t (H ⊗ₖ (1 : Matrix α α (PowerSeries ℂ))) := by
  ext ⟨i,s,a⟩ ⟨j,u,b⟩
  have hx := congrFun (congrFun hX (i,s)) (j,u)
  change X (Sum.inl (i,s)) (Sum.inl (j,u)) = _ at hx
  change X (Sum.inl (i,s)) (Sum.inl (j,u)) * (1 : Matrix α α ℂ) a b = _
  rw [hx]
  by_cases hab : a=b <;> by_cases hji : j.val ≤ i.val <;>
    simp [blockTruncHom_apply,Matrix.kroneckerMap_apply,Matrix.one_apply,hab,hji]

theorem left_data
    {σ : Type} {α : Type} {β : Type} [Fintype σ] [Fintype α] [Fintype β] [DecidableEq σ] [DecidableEq α] [DecidableEq β] (t : ℕ) (X : Matrix ((Fin t × α) ⊕ β) ((Fin t × α) ⊕ β) ℂ)
    (H : Matrix α α (PowerSeries ℂ)) (hX : X.toBlocks₁₁ = blockTruncHom t H) :
    (left (σ := σ) t X).toBlocks₁₁ =
      blockTruncHom t ((1 : Matrix σ σ (PowerSeries ℂ)) ⊗ₖ H) := by
  ext ⟨i,s,a⟩ ⟨j,u,b⟩
  have hx := congrFun (congrFun hX (i,a)) (j,b)
  change X (Sum.inl (i,a)) (Sum.inl (j,b)) = _ at hx
  change (1 : Matrix σ σ ℂ) s u * X (Sum.inl (i,a)) (Sum.inl (j,b)) = _
  rw [hx]
  by_cases hsu : s=u <;> by_cases hji : j.val ≤ i.val <;>
    simp [blockTruncHom_apply,Matrix.kroneckerMap_apply,Matrix.one_apply,hsu,hji]

theorem right_state
    {σ : Type} {ρ : Type} {α : Type} [Fintype σ] [Fintype ρ] [Fintype α] [DecidableEq σ] [DecidableEq ρ] [DecidableEq α] (t : ℕ) (X : Matrix ((Fin t × σ) ⊕ ρ) ((Fin t × σ) ⊕ ρ) ℂ)
    (E : Matrix σ ρ (PowerSeries ℂ)) (hX : X.toBlocks₁₂ = coefficientColumns t E) :
    (right (α := α) t X).toBlocks₁₂ =
      coefficientColumns t (E ⊗ₖ (1 : Matrix α α (PowerSeries ℂ))) := by
  ext ⟨i,s,a⟩ ⟨u,b⟩
  have hx := congrFun (congrFun hX (i,s)) u
  change X (Sum.inl (i,s)) (Sum.inr u) = _ at hx
  change X (Sum.inl (i,s)) (Sum.inr u) * (1 : Matrix α α ℂ) a b = _
  rw [hx]
  by_cases hab : a=b <;>
    simp [coefficientColumns,Matrix.kroneckerMap_apply,Matrix.one_apply,hab]

theorem left_state
    {σ : Type} {α : Type} {β : Type} [Fintype σ] [Fintype α] [Fintype β] [DecidableEq σ] [DecidableEq α] [DecidableEq β] (t : ℕ) (X : Matrix ((Fin t × α) ⊕ β) ((Fin t × α) ⊕ β) ℂ)
    (E : Matrix α β (PowerSeries ℂ)) (hX : X.toBlocks₁₂ = coefficientColumns t E) :
    (left (σ := σ) t X).toBlocks₁₂ =
      coefficientColumns t ((1 : Matrix σ σ (PowerSeries ℂ)) ⊗ₖ E) := by
  ext ⟨i,s,a⟩ ⟨u,b⟩
  have hx := congrFun (congrFun hX (i,a)) b
  change X (Sum.inl (i,a)) (Sum.inr b) = _ at hx
  change (1 : Matrix σ σ ℂ) s u * X (Sum.inl (i,a)) (Sum.inr b) = _
  rw [hx]
  by_cases hsu : s=u <;>
    simp [coefficientColumns,Matrix.kroneckerMap_apply,Matrix.one_apply,hsu]

end TimeLifts
end ExactFourier

end

section
/-! The same exact tensor index for scalar, polynomial, and series matrices.
The zero tensor power has one coordinate and is identity. -/
namespace ExactFourier
open scoped Kronecker BigOperators
open Triangular TensorTools
namespace TensorAxis

variable {α : Type} [Fintype α] [DecidableEq α]
variable {R S : Type} [CommSemiring R] [CommSemiring S]

theorem map_power
    {α : Type} [Fintype α] [DecidableEq α] {R : Type} {S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) (A : Matrix α α R) (k : ℕ) :
    (power A k).map f = power (A.map f) k := by
  induction k with
  | zero => simp [power]
  | succ k ih =>
    ext i j
    change f (power A k i.1 j.1 * A i.2 j.2) =
      power (A.map f) k i.1 j.1 * f (A i.2 j.2)
    rw [map_mul]
    exact congrArg (fun x => x * f (A i.2 j.2)) (congrFun (congrFun ih i.1) j.1)



theorem price_power (p : MatrixPrice) (A : Matrix α α ℂ) (hA : IsUnit A) (k : ℕ) :
    p.value (power A k) = (Fintype.card (Fibers α k) : ℝ) * p.value A := by
  induction k with
  | zero => simp [power,p.one]
  | succ k ih =>
    rw [power,p.tensor _ _ (unit_power A hA k) hA,ih,calls_card_succ]
    push_cast
    ring

end TensorAxis
end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.CascadeWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier
open scoped Kronecker BigOperators
open TensorAxis CoefficientTime TensorTools
namespace Cascade

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem unit (K : Matrix (α ⊕ β) (α ⊕ β) ℂ) (hK : IsUnit K) (t k : ℕ) :
    IsUnit (run K t k) := by
  induction k with
  | zero => exact isUnit_one
  | succ k ih =>
    exact AxisJoin.unit _ _ (TimeLifts.right_unit _ _ ih)
      (TimeLifts.left_unit _ _ (CellStream.unit K hK t))

theorem price (p : MatrixPrice) (K : Matrix (α ⊕ β) (α ⊕ β) ℂ)
    (hK : IsUnit K) (t k : ℕ) :
    p.value (run K t k) ≤ (t : ℝ) * Fintype.card (Fibers α k) * p.value K := by
  induction k with
  | zero => simp [run,p.one]
  | succ k ih =>
    have hj := AxisJoin.price p (TimeLifts.right (α := α) t (run K t k))
      (TimeLifts.left (σ := Space α k) t (CellStream.run K t))
      (TimeLifts.right_unit _ _ (unit K hK t k))
      (TimeLifts.left_unit _ _ (CellStream.unit K hK t))
    change p.value (run K t (k+1)) ≤ _ at hj
    rw [TimeLifts.right_price p _ _ (unit K hK t k),
      TimeLifts.left_price p _ _ (CellStream.unit K hK t)] at hj
    have h1 := mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg (Fintype.card α) : (0:ℝ) ≤ _)
    have h2 := mul_le_mul_of_nonneg_left (CellStream.price p K hK t)
      (Nat.cast_nonneg (Fintype.card (Space α k)) : (0:ℝ) ≤ _)
    rw [Triangular.calls_card_succ]
    push_cast
    nlinarith only [hj,h1,h2]

variable (M : Matrix α α ℂ) (C : Matrix α β ℂ) (B : Matrix β α ℂ) (D : Matrix β β ℂ)

theorem data_block (t k : ℕ) :
    (run (Matrix.fromBlocks M C B D) t k).toBlocks₁₁ =
      blockTruncHom t (power (CellSeries.transfer M C B D) k) := by
  induction k with
  | zero =>
    simp only [run,power,map_one]
    ext i j
    simp [Matrix.toBlocks₁₁,Matrix.one_apply]
  | succ k ih =>
    change (TimeLifts.left (σ := Space α k) t (CellStream.run (Matrix.fromBlocks M C B D) t)).toBlocks₁₁ *
      (TimeLifts.right (α := α) t (run (Matrix.fromBlocks M C B D) t k)).toBlocks₁₁ = _
    rw [TimeLifts.right_data _ _ _ ih,
      TimeLifts.left_data _ _ _ (CellStream.data_block M C B D t),← map_mul,
      ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
    rfl

theorem columns_fromCols {σ ρ τ : Type} (t : ℕ)
    (E : Matrix σ ρ (PowerSeries ℂ)) (F : Matrix σ τ (PowerSeries ℂ)) :
    coefficientColumns t (Matrix.fromCols E F) =
      Matrix.fromCols (coefficientColumns t E) (coefficientColumns t F) := by
  ext i j; cases j <;> rfl

theorem state_block (t k : ℕ) :
    (run (Matrix.fromBlocks M C B D) t k).toBlocks₁₂ =
      coefficientColumns t (response (CellSeries.transfer M C B D) (CellSeries.state C D) k) := by
  induction k with
  | zero => ext i j; exact PEmpty.elim j
  | succ k ih =>
    change Matrix.fromCols
      ((TimeLifts.left (σ := Space α k) t (CellStream.run (Matrix.fromBlocks M C B D) t)).toBlocks₁₁ *
        (TimeLifts.right (α := α) t (run (Matrix.fromBlocks M C B D) t k)).toBlocks₁₂)
      (TimeLifts.left (σ := Space α k) t (CellStream.run (Matrix.fromBlocks M C B D) t)).toBlocks₁₂ = _
    rw [TimeLifts.left_data _ _ _ (CellStream.data_block M C B D t),
      TimeLifts.right_state _ _ _ ih,
      TimeLifts.left_state _ _ _ (CellStream.state_block M C B D t),
      blocks_mul_columns,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
    exact (columns_fromCols _ _ _).symm

end Cascade
end ExactFourier

end

section
/-! Polynomial clearing for the cascade (05-corners:327–369). No inverse of D
and no genericity of evaluation points is used. -/
namespace ExactFourier
namespace CellPoly
open Polynomial
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem map_smul {R S : Type} [CommSemiring R] [CommSemiring S] {ι κ : Type}
    (f : R →+* S) (a : R) (A : Matrix ι κ R) :
    (a • A).map f = f a • A.map f := by
  ext i j; exact f.map_mul _ _

@[simp] theorem map_Z
    {β : Type} [Fintype β] [DecidableEq β] (D : Matrix β β ℂ) :
    (Z D).map ps = 1 - (PowerSeries.X : PowerSeries ℂ) • D.map PowerSeries.C := by
  rw [Z,Matrix.map_sub _ (map_sub ps),map_smul,Matrix.map_one _ (map_zero ps) (map_one ps),map_const]
  simp

@[simp] theorem eval_Z_zero
    {β : Type} [Fintype β] [DecidableEq β] (D : Matrix β β ℂ) : (Z D).map (evalRingHom 0) = 1 := by
  rw [Z,Matrix.map_sub _ (map_sub (evalRingHom 0)),map_smul]
  simp
@[simp] theorem eval_a_zero (D : Matrix β β ℂ) : (a D).eval 0 = 1 := by
  change evalRingHom 0 ((Z D).det) = 1
  rw [RingHom.map_det,RingHom.mapMatrix_apply,eval_Z_zero,Matrix.det_one]
@[simp] theorem eval_F_zero
    {α : Type} {β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (M : Matrix α α ℂ) (C : Matrix α β ℂ)
    (B : Matrix β α ℂ) (D : Matrix β β ℂ) :
    (F M C B D).map (evalRingHom 0) = M := by
  rw [F,Matrix.map_add _ (map_add (evalRingHom 0)),map_smul,map_smul]
  simp only [coe_evalRingHom,eval_a_zero,one_smul,eval_X,zero_smul,add_zero]
  ext i j; simp
@[simp] theorem eval_b_zero (M : Matrix α α ℂ) (C : Matrix α β ℂ)
    (B : Matrix β α ℂ) (D : Matrix β β ℂ) : (b M C B D).eval 0 = M.det := by
  change evalRingHom 0 ((F M C B D).det) = _
  rw [RingHom.map_det,RingHom.mapMatrix_apply,eval_F_zero]

theorem cleared_resolvent (D : Matrix β β ℂ) :
    ps (a D) • CellSeries.resolvent D = (R D).map ps := by
  have h := congrArg (fun A : Matrix β β (Polynomial ℂ) => A.map ps) (Matrix.adjugate_mul (Z D))
  rw [Matrix.map_mul,map_smul,Matrix.map_one _ (map_zero ps) (map_one ps)] at h
  change (R D).map ps * (Z D).map ps = ps (a D) • 1 at h
  have hz := CellSeries.resolvent_right_inverse D
  rw [← map_Z] at hz
  calc
    ps (a D) • CellSeries.resolvent D = (ps (a D) • (1 : Matrix β β (PowerSeries ℂ))) * CellSeries.resolvent D := by rw [Matrix.smul_mul,one_mul]
    _ = (R D).map ps * ((Z D).map ps * CellSeries.resolvent D) := by rw [← h,Matrix.mul_assoc]
    _ = (R D).map ps := by rw [hz,mul_one]

theorem cleared_state
    {α : Type} {β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (C : Matrix α β ℂ) (D : Matrix β β ℂ) :
    ps (a D) • CellSeries.state C D = (C.map Polynomial.C * R D).map ps := by
  rw [Matrix.map_mul,map_const,CellSeries.state,← Matrix.mul_smul,cleared_resolvent]

theorem cleared_transfer (M : Matrix α α ℂ) (C : Matrix α β ℂ)
    (B : Matrix β α ℂ) (D : Matrix β β ℂ) :
    ps (a D) • CellSeries.transfer M C B D = (F M C B D).map ps := by
  rw [F,Matrix.map_add _ (map_add ps),map_smul,map_smul,Matrix.map_mul,map_const,map_const,
    CellSeries.transfer,smul_add,smul_comm (ps (a D)) (PowerSeries.X : PowerSeries ℂ),
    ← Matrix.smul_mul,cleared_state]
  simp

theorem right_clearing (M : Matrix α α ℂ) (C : Matrix α β ℂ)
    (B : Matrix β α ℂ) (D : Matrix β β ℂ) :
    CellSeries.transfer M C B D * (L M C B D).map ps = ps (b M C B D) • 1 := by
  rw [L,map_smul,Matrix.mul_smul,← Matrix.smul_mul,cleared_transfer,← Matrix.map_mul]
  have h := Matrix.mul_adjugate (F M C B D)
  change F M C B D * J M C B D = b M C B D • 1 at h
  rw [h,map_smul,Matrix.map_one _ (map_zero ps) (map_one ps)]

theorem state_clearing (M : Matrix α α ℂ) (C : Matrix α β ℂ)
    (B : Matrix β α ℂ) (D : Matrix β β ℂ) :
    CellSeries.transfer M C B D * (T M C B D).map ps =
      ps (b M C B D) • CellSeries.state C D := by
  rw [T,Matrix.mul_assoc,Matrix.map_mul,← cleared_state,Matrix.mul_smul,Matrix.mul_smul,
    ← Matrix.mul_assoc,← Matrix.smul_mul]
  have hL : ps (a D) • (CellSeries.transfer M C B D * (J M C B D).map ps) =
      ps (b M C B D) • 1 := by
    have h := right_clearing M C B D
    simpa [L,map_smul,Matrix.mul_smul] using h
  rw [hL,Matrix.smul_mul,Matrix.one_mul]

end CellPoly
end ExactFourier

end

section
namespace ExactFourier
open scoped Kronecker
open TensorAxis
namespace Cascade
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable {R : Type} [CommSemiring R]

theorem power_smul
    {α : Type} [Fintype α] [DecidableEq α] {R : Type} [CommSemiring R] (c : R) (A : Matrix α α R) (k : ℕ) :
    power (c • A) k = c^k • power A k := by
  induction k with
  | zero => simp [power]
  | succ k ih =>
    rw [power,ih,Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,pow_succ]
    rfl

theorem map_cleared
    {α : Type} {β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {R : Type} [CommSemiring R] {S : Type} [CommSemiring S] (f : R →+* S)
    (b : R) (L : Matrix α α R) (T : Matrix α β R) (k : ℕ) :
    (cleared b L T k).map f = cleared (f b) (L.map f) (T.map f) k := by
  induction k with
  | zero => ext i j; exact PEmpty.elim j
  | succ k ih =>
    ext i j
    cases j with
    | inl j =>
      change f (b * (cleared b L T k i.1 j.1 * (1 : Matrix α α R) i.2 j.2)) = _
      rw [map_mul,map_mul]
      have he := congrFun (congrFun ih i.1) j.1
      change f (cleared b L T k i.1 j.1) = _ at he
      rw [he]
      by_cases hij : i.2=j.2 <;> simp [cleared,Matrix.one_apply,hij,Matrix.kroneckerMap_apply]
    | inr j =>
      change f (power L k i.1 j.1 * T i.2 j.2) = _
      rw [map_mul]
      have he := congrFun (congrFun (map_power f L k) i.1) j.1
      change f (power L k i.1 j.1) = _ at he
      rw [he]
      rfl

theorem clearing_identity
    {α : Type} {β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (c : PowerSeries ℂ) (H L : Matrix α α (PowerSeries ℂ))
    (S T : Matrix α β (PowerSeries ℂ)) (hL : H*L=c•1) (hT : H*T=c•S) (k : ℕ) :
    power H k * cleared c L T k = c^k • response H S k := by
  induction k with
  | zero => simp [cleared,response,power]
  | succ k ih =>
    change (power H k ⊗ₖ H) * Matrix.fromCols _ _ = _
    rw [Matrix.mul_fromCols,Matrix.mul_smul,← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul,ih,Matrix.mul_one,mul_power,hL,hT,power_smul,power_one,
      Matrix.smul_kronecker,Matrix.kronecker_smul,Matrix.smul_kronecker,smul_smul,smul_smul]
    rw [mul_comm c (c^k),← pow_succ]
    ext i j; cases j <;> rfl

theorem cell_clearing (M : Matrix α α ℂ) (C : Matrix α β ℂ)
    (B : Matrix β α ℂ) (D : Matrix β β ℂ) (k : ℕ) :
    power (CellSeries.transfer M C B D) k *
      (cleared (CellPoly.b M C B D) (CellPoly.L M C B D) (CellPoly.T M C B D) k).map CellPoly.ps =
    CellPoly.ps ((CellPoly.b M C B D)^k) •
      response (CellSeries.transfer M C B D) (CellSeries.state C D) k := by
  rw [map_cleared,map_pow]
  exact clearing_identity _ _ _ _ _ (CellPoly.right_clearing M C B D)
    (CellPoly.state_clearing M C B D) k

end Cascade
end ExactFourier

end

section
namespace ExactFourier
open scoped BigOperators Kronecker
namespace PolynomialMatrix
variable {ι κ τ υ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype υ]

theorem le_bound (A : Matrix ι κ (Polynomial ℂ)) (i : ι) (j : κ) :
    (A i j).natDegree ≤ bound A := by
  calc
    (A i j).natDegree ≤ ∑ v, (A i v).natDegree :=
      Finset.single_le_sum (f := fun v => (A i v).natDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    _ ≤ ∑ u, ∑ v, (A u v).natDegree :=
      Finset.single_le_sum (f := fun u => ∑ v, (A u v).natDegree)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem bounded_one
    {ι : Type} [Fintype ι] [DecidableEq ι] : Bounded (1 : Matrix ι ι (Polynomial ℂ)) 0 := by
  intro i j
  by_cases h : i=j <;> simp [Matrix.one_apply,h]

theorem bounded_tensor
    {ι : Type} {κ : Type} {τ : Type} {υ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype υ] (A : Matrix ι κ (Polynomial ℂ)) (B : Matrix τ υ (Polynomial ℂ))
    {d e : ℕ} (hA : Bounded A d) (hB : Bounded B e) : Bounded (A ⊗ₖ B) (d+e) := by
  intro i j
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hA _ _) (hB _ _))

theorem bounded_smul
    {ι : Type} {κ : Type} [Fintype ι] [Fintype κ] (b : Polynomial ℂ) (A : Matrix ι κ (Polynomial ℂ))
    {d e : ℕ} (hb : b.natDegree≤d) (hA : Bounded A e) : Bounded (b•A) (d+e) := by
  intro i j
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hb (hA i j))

theorem bounded_power {α : Type} [Fintype α] [DecidableEq α]
    (A : Matrix α α (Polynomial ℂ)) {d : ℕ} (hA : Bounded A d) (k : ℕ) :
    Bounded (TensorAxis.power A k) (k*d) := by
  induction k with
  | zero => simpa [TensorAxis.power] using (bounded_one (ι := PUnit))
  | succ k ih => simpa [TensorAxis.power,Nat.succ_mul] using bounded_tensor _ _ ih hA

end PolynomialMatrix
namespace Cascade
open PolynomialMatrix TensorAxis
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem bounded_cleared
    {α : Type} {β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (b : Polynomial ℂ) (L : Matrix α α (Polynomial ℂ))
    (T : Matrix α β (Polynomial ℂ)) {d : ℕ}
    (hb : b.natDegree≤d) (hL : Bounded L d) (hT : Bounded T d) (k : ℕ) :
    Bounded (cleared b L T k) (k*d) := by
  induction k with
  | zero => intro i j; exact PEmpty.elim j
  | succ k ih =>
    intro i j
    cases j with
    | inl j =>
      have h := bounded_smul b _ hb (bounded_tensor _ _ ih (bounded_one (ι := α))) i j
      simpa [cleared,Nat.succ_mul,Nat.add_comm] using h
    | inr j =>
      have h := bounded_tensor _ _ (bounded_power L hL k) hT i j
      simpa [cleared,Nat.succ_mul] using h

theorem exists_cleared_degree (b : Polynomial ℂ) (L : Matrix α α (Polynomial ℂ))
    (T : Matrix α β (Polynomial ℂ)) :
    ∃ d : ℕ, ∀ k, Bounded (cleared b L T k) (k*d) := by
  let d := b.natDegree + bound L + bound T
  refine ⟨d,fun k => bounded_cleared b L T ?_ ?_ ?_ k⟩
  · dsimp [d]; omega
  · intro i j; have h := le_bound L i j; dsimp [d]; omega
  · intro i j; have h := le_bound T i j; dsimp [d]; omega

end Cascade
end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.CircuitExtensions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier







theorem LinearDAG.eval_butterflies {n m : ℕ} (C : LinearDAG n (m+m))
    (c : Fin m → ℂ) (x : Fin n → ℂ) :
    (C.butterflies c).eval x = Fin.addCases
      (fun i => C.eval x (Fin.castAdd m i) + c i * C.eval x (Fin.natAdd m i))
      (fun i => C.eval x (Fin.castAdd m i) - c i * C.eval x (Fin.natAdd m i)) := by
  let gs : Fin m → Gate (n+1+C.size) := fun i =>
    Gate.scale (c i) (C.outputs (Fin.natAdd m i))
  let gb : Fin (m+m) → Gate (n+1+(C.size+m)) := Fin.addCases
    (fun i => Gate.add (keepIndex (C.outputs (Fin.castAdd m i))) (gateIndex i))
    (fun i => Gate.sub (keepIndex (C.outputs (Fin.castAdd m i))) (gateIndex i))
  have hs := C.program.eval_emit gs x
  have hb := (C.program.emit gs).eval_emit gb x
  funext i
  change (C.program.emit gs |>.emit gb).eval x (gateIndex i) = _
  rw [hb.2]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [gb, Fin.addCases_left, Gate.eval, hs.1, hs.2, gs]
    rfl
  · simp only [gb, Fin.addCases_right, Gate.eval, hs.1, hs.2, gs]
    rfl

end ExactFourier

end

section
/-! Finite-index wrappers for the exact charged DAG model. These are used for the
state-clearing tensor-axis maps in the cascade and coefficient boundary cost. -/
namespace ExactFourier
open scoped BigOperators Kronecker

namespace TypedDAG
variable {ι κ τ υ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype υ]


























end TypedDAG
end ExactFourier

end

section
/-! Charged scalar DAGs for the tensor-axis local maps used in the cascade. -/
namespace ExactFourier
open scoped Kronecker
namespace TypedDAG
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

theorem eval_blockCols (C : TypedDAG ι κ) (D : TypedDAG τ κ)
    (A : Matrix κ ι ℂ) (B : Matrix κ τ ℂ)
    (hC : ∀ x, C.eval x=A.mulVec x) (hD : ∀ x, D.eval x=B.mulVec x) (x : ι ⊕ τ → ℂ) :
    (blockCols C D).eval x = (Matrix.fromCols A B).mulVec x := by
  rw [blockCols,eval_comp,eval_fanout,eval_inputs,eval_inputs,eval_addPair,hC,hD,Matrix.fromCols_mulVec]
  rfl

theorem eval_scalar (c : ℂ) (C : TypedDAG ι κ) (A : Matrix κ ι ℂ)
    (hC : ∀ x, C.eval x=A.mulVec x) (x : ι → ℂ) :
    (scalar c C).eval x = (c • A).mulVec x := by
  simp only [scalar,eval_comp,eval_scale,hC,Matrix.smul_mulVec]
  rfl

variable {α : Type} [Fintype α] [DecidableEq α]





end TypedDAG
end ExactFourier

end

section
/-! Exact charged reconstruction of coefficient vectors from finitely many
scalar evaluations. All interpolation constants are prechosen and charged;
no pole avoidance or analytic limit is used. -/
namespace ExactFourier
open scoped BigOperators
namespace PolynomialDAG
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem nodes_injective (m : ℕ) : Function.Injective (nodes m) := by
  intro i j h
  apply Fin.ext
  dsimp [nodes] at h
  exact_mod_cast h

theorem coeff_interpolate (f : Polynomial ℂ) (m : ℕ) (hf : f.natDegree < m) (i : Fin m) :
    f.coeff i.val = ∑ j, weights m i j * f.eval (nodes m j) := by
  have hd : f.degree < (Finset.univ : Finset (Fin m)).card := by
    simp only [Finset.card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hf)
  have h := congrArg (fun q : Polynomial ℂ => q.coeff i.val)
    (Lagrange.eq_interpolate (nodes_injective m).injOn hd)
  simpa [Lagrange.interpolate_apply,weights,Polynomial.finsetSum_coeff,mul_comm] using h

theorem size_reconstruct (m : ℕ) (C : Fin m → TypedDAG ι κ) :
    (reconstruct m C).size = (∑ i, (C i).size) + 2*m*m*Fintype.card κ := by
  simp [reconstruct,TypedDAG.size_stackFin]
  ring

theorem eval_reconstruct (A : Matrix κ ι (Polynomial ℂ)) (m : ℕ)
    (hA : ∀ i j, (A i j).natDegree < m) (C : Fin m → TypedDAG ι κ)
    (hC : ∀ j x, (C j).eval x = (evalMatrix A (nodes m j)).mulVec x) (x : ι → ℂ) :
    (reconstruct m C).eval x = (coefficients A m).mulVec x := by
  funext ⟨i,u⟩
  simp only [reconstruct,TypedDAG.eval_outputs,TypedDAG.eval_comp,TypedDAG.eval_inputs,
    TypedDAG.eval_parallel,TypedDAG.eval_matrix,TypedDAG.eval_stackFin,Function.comp_apply,
    Prod.swap,hC,Matrix.mulVec,dotProduct]
  change (∑ j, weights m i j * ∑ v, evalMatrix A (nodes m j) u v * x v) =
    ∑ v, (A u v).coeff i.val * x v
  simp_rw [coeff_interpolate _ m (hA _ _) i,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro j hj
  simp [evalMatrix,mul_assoc]

theorem eval_pad (A : Matrix κ ι (Polynomial ℂ)) (m t : ℕ)
    (hA : ∀ i j, (A i j).natDegree < m) (x : ι → ℂ) :
    (pad m t).eval ((coefficients A m).mulVec x) = (coefficients A t).mulVec x := by
  funext ⟨i,u⟩
  rw [pad,TypedDAG.eval_wires]
  by_cases hi : i.val < m
  · simp [hi,coefficients,Matrix.mulVec,dotProduct]
  · simp only [hi]
    symm
    apply Finset.sum_eq_zero
    intro v hv
    have hz := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hA u v) (Nat.le_of_not_gt hi))
    simp [coefficients,hz]

theorem exists_coefficients (A : Matrix κ ι (Polynomial ℂ)) (m t s : ℕ)
    (hA : ∀ i j, (A i j).natDegree < m)
    (hC : ∀ z : ℂ, ∃ C : TypedDAG ι κ, C.size ≤ s ∧ ∀ x, C.eval x=(evalMatrix A z).mulVec x) :
    ∃ C : TypedDAG ι (Fin t × κ), C.size ≤ m*s+2*m*m*Fintype.card κ ∧
      ∀ x, C.eval x=(coefficients A t).mulVec x := by
  classical
  choose C hs he using fun j : Fin m => hC (nodes m j)
  refine ⟨(pad m t).comp (reconstruct m C),?_,?_⟩
  · rw [TypedDAG.size_comp,size_pad,Nat.add_zero,size_reconstruct]
    apply Nat.add_le_add_right
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hs j))
  · intro x
    rw [TypedDAG.eval_comp,eval_reconstruct A m hA C he,eval_pad A m t hA]

end PolynomialDAG
end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.ClearedCircuit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/-! The O_K(k² n^k) evaluation DAG and O_K((k+1)³ n^k) coefficient
DAG for the literal polynomial state correction, uniform in truncation length. -/
namespace ExactFourier
open scoped Kronecker
open TensorAxis TypedDAG PolynomialDAG
namespace Cascade
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem eval_clearedDAG
    {α : Type} {β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (b : ℂ) (L : Matrix α α ℂ) (T : Matrix α β ℂ)
    (k : ℕ) (x : States α β k → ℂ) :
    (clearedDAG b L T k).eval x = (cleared b L T k).mulVec x := by
  induction k with
  | zero => funext j; simp [clearedDAG,cleared]
  | succ k ih =>
    apply eval_blockCols _ _ _ _ ?_ ?_ x
    · exact fun y => eval_scalar _ _ _ (fun z => eval_tensor _ _ _ _ ih
        (fun z => by simp) z) y
    · exact fun y => eval_tensor _ _ _ _ (eval_tensorPower L k) (eval_matrix T) y

theorem size_clearedDAG
    {α : Type} {β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (b : ℂ) (L : Matrix α α ℂ) (T : Matrix α β ℂ) (k : ℕ) :
    (clearedDAG b L T k).size ≤
      2*(Fintype.card β+Fintype.card α+1)*k^2*Fintype.card α^k := by
  let n := Fintype.card α
  let r := Fintype.card β
  change _ ≤ 2*(r+n+1)*k^2*n^k
  induction k with
  | zero => simp [clearedDAG]
  | succ k ih =>
    have hc : (clearedDAG b L T (k+1)).size = n*(clearedDAG b L T k).size +
        (2*r+2*n*k+2)*(n^k*n) := by
      simp [clearedDAG,size_tensorPower,Fintype.card_prod,card_space,n,r]
      ring
    rw [hc,pow_succ]
    calc
      n*(clearedDAG b L T k).size + (2*r+2*n*k+2)*(n^k*n) ≤
          (2*(r+n+1)*k^2 + (2*r+2*n*k+2))*(n^k*n) := by
        have h := Nat.mul_le_mul_left n ih
        nlinarith only [h]
      _ ≤ 2*(r+n+1)*(k+1)^2*(n^k*n) := by
        apply Nat.mul_le_mul_right
        nlinarith

theorem exists_cleared_coeff_dag (b : Polynomial ℂ) (L : Matrix α α (Polynomial ℂ))
    (T : Matrix α β (Polynomial ℂ)) :
    ∃ A : ℕ, ∀ k t, ∃ C : TypedDAG (States α β k) (Fin t × Space α k),
      C.size ≤ A*(k+1)^3*Fintype.card α^k ∧
      ∀ x, C.eval x=(coefficients (cleared b L T k) t).mulVec x := by
  obtain ⟨d,hd⟩ := exists_cleared_degree b L T
  let a := 2*(Fintype.card β+Fintype.card α+1)
  refine ⟨(d+1)*a+2*(d+1)^2,?_⟩
  intro k t
  have hcirc : ∀ z : ℂ, ∃ C : TypedDAG (States α β k) (Space α k),
      C.size ≤ a*k^2*Fintype.card α^k ∧
      ∀ x, C.eval x=(evalMatrix (cleared b L T k) z).mulVec x := by
    intro z
    refine ⟨clearedDAG (b.eval z) (L.map (Polynomial.evalRingHom z)) (T.map (Polynomial.evalRingHom z)) k,
      size_clearedDAG _ _ _ k,?_⟩
    intro x
    rw [eval_clearedDAG]
    change _ = ((cleared b L T k).map (Polynomial.evalRingHom z)).mulVec x
    rw [map_cleared]
    rfl
  obtain ⟨C,hC,he⟩ := exists_coefficients (cleared b L T k) (k*d+1) t
    (a*k^2*Fintype.card α^k) (fun i j => Nat.lt_succ_of_le (hd k i j)) hcirc
  refine ⟨C,le_trans hC ?_,he⟩
  rw [card_space]
  have hm : k*d+1 ≤ (d+1)*(k+1) := by nlinarith
  have hk : k^2 ≤ (k+1)^2 := Nat.pow_le_pow_left (by omega) 2
  have h1 := Nat.mul_le_mul hm (Nat.mul_le_mul_left a hk)
  have h2 := Nat.mul_le_mul hm hm
  calc
    (k*d+1)*(a*k^2*Fintype.card α^k)+2*(k*d+1)*(k*d+1)*Fintype.card α^k =
        ((k*d+1)*(a*k^2)+2*((k*d+1)^2))*Fintype.card α^k := by ring
    _ ≤ (((d+1)*a+2*(d+1)^2)*(k+1)^3)*Fintype.card α^k := by
      apply Nat.mul_le_mul_right
      have hp : (k+1)^2 ≤ (k+1)^3 := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    _ = _ := by ring

end Cascade
end ExactFourier

end

section
/-! Exact finite elimination of initial-state contamination. No corner principle
is used: only the already proved triangular monotonicity and dirty shear replay. -/
namespace ExactFourier
open scoped Kronecker BigOperators

namespace TypedDAG
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem circuit_eval_of_matrix (C : TypedDAG ι κ) (A : Matrix κ ι ℂ)
    (hC : ∀ x, C.eval x = A.mulVec x) (x : Fin (Fintype.card ι) → ℂ) :
    C.circuit.eval x =
      (Matrix.reindex (Fintype.equivFin κ) (Fintype.equivFin ι) A).mulVec x := by
  funext j
  have h := congrFun (hC (x ∘ Fintype.equivFin ι)) ((Fintype.equivFin κ).symm j)
  simp only [eval, Function.comp_def, Equiv.apply_symm_apply] at h
  rw [h]
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
  simpa only [Equiv.apply_symm_apply] using ((Fintype.equivFin ι).symm.sum_comp
    (fun i => A ((Fintype.equivFin κ).symm j) i * x (Fintype.equivFin ι i))).symm

theorem shear_price (p : MatrixPrice) [DecidableEq ι] [DecidableEq κ]
    (C : TypedDAG ι κ) (A : Matrix κ ι ℂ) (hC : ∀ x, C.eval x = A.mulVec x) :
    p.value (rectangularShear A) ≤ 8 * (C.size : ℝ) + 2 * Fintype.card κ := by
  have he : Matrix.reindex (Equiv.sumCongr (Fintype.equivFin κ) (Fintype.equivFin ι))
        (Equiv.sumCongr (Fintype.equivFin κ) (Fintype.equivFin ι)) (rectangularShear A) =
      rectangularShear (Matrix.reindex (Fintype.equivFin κ) (Fintype.equivFin ι) A) := by
    ext i j
    cases i <;> cases j <;>
      simp [Matrix.reindex_apply, rectangularShear, Matrix.fromBlocks, Matrix.one_apply]
  have h := p.rectangularShear_bound C.circuit _ (circuit_eval_of_matrix C A hC)
  rw [← he, p.reindex _ _ (rectangularShear_unit A)] at h
  exact h
end TypedDAG

namespace MatrixPrice
variable (p : MatrixPrice) {α β : Type} [Fintype α] [Fintype β]
  [DecidableEq α] [DecidableEq β]

theorem eliminate_top_right (A P : Matrix α α ℂ) (E Q : Matrix α β ℂ)
    (B : Matrix β α ℂ) (D : Matrix β β ℂ)
    (hK : IsUnit (Matrix.fromBlocks A E B D)) (hA : IsUnit A) (hP : IsUnit P)
    (hQ : A * P * Q = E) :
    p.value A ≤ p.value (Matrix.fromBlocks A E B D) +
      2 * p.value P + p.value (rectangularShear Q) := by
  let K := Matrix.fromBlocks A E B D
  let PP := Matrix.fromBlocks P 0 0 (1 : Matrix β β ℂ)
  let L := K * PP * rectangularShear (-Q)
  have hPP : IsUnit PP := Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨hP,isUnit_one⟩
  have hL : IsUnit L := (hK.mul hPP).mul (rectangularShear_unit (-Q))
  have he : L = Matrix.fromBlocks (A*P) 0 (B*P) (D-B*P*Q) := by
    dsimp [L,K,PP,rectangularShear]
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero,       add_zero, zero_add, Matrix.mul_one, Matrix.mul_neg]
    rw [hQ, neg_add_cancel]
    simp only [sub_eq_add_neg, add_comm]
  have hD : IsUnit (D-B*P*Q) :=
    (Matrix.isUnit_fromBlocks_zero₁₂.mp (he ▸ hL)).2
  have hlower := p.lower_triangular (A*P) (B*P) (D-B*P*Q) (hA.mul hP) hD
  rw [← he] at hlower
  have hnonneg := p.nonneg _ hD
  have h1 := p.mul_le K PP hK hPP
  have h2 := p.mul_le (K*PP) (rectangularShear (-Q)) (hK.mul hPP)
    (rectangularShear_unit (-Q))
  change p.value L ≤ _ at h2
  rw [p.rectangularShear_neg] at h2
  have hpp : p.value PP = p.value P := p.identity_pad P hP
  rw [hpp] at h1
  have hi : IsUnit P⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hP
  have h3 := p.mul_le (A*P) P⁻¹ (hA.mul hP) hi
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv P (Matrix.isUnit_iff_isUnit_det _ |>.mp hP),
    Matrix.mul_one, p.inverse P hP] at h3
  dsimp only [K] at h1 h2
  linarith

end MatrixPrice
end ExactFourier

end

section
/-! Radix-two algebra used by the scalar-convolution bound in the missing main
proof. This is the ordinary O(n log n) support algorithm, NOT a main saving. -/
namespace ExactFourier.RadixTwo
open scoped BigOperators
open Polynomial























end ExactFourier.RadixTwo

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.FFTCircuit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/-! The exact radix-two DAG needed by scalar convolution in the missing main proof.
All multiplies by the roots and normalization scalars are charged. -/
namespace ExactFourier.RadixTwo
open scoped BigOperators

theorem exists_fft_dag (k : ℕ) (ω : ℂ) (hω : IsPrimitiveRoot ω (2^k)) :
    ∃ C : LinearDAG (2^k) (2^k), C.size ≤ 3*k*2^k ∧
      ∀ x, C.eval x = eval (2^k) ω x := by
  induction k generalizing ω with
  | zero =>
      refine ⟨LinearDAG.wires (fun i => i.castSucc), by simp [LinearDAG.wires], ?_⟩
      intro x
      funext i
      have hi : i = 0 := by
        apply Fin.ext
        have h := i.isLt
        simp only [pow_zero] at h
        omega
      simp [LinearDAG.eval_wires, eval, evalAt, hi]
  | succ k ih =>
      have hn : 0 < 2^k := pow_pos (by decide) _
      have hEq : 2^(k+1) = 2^k + 2^k := by rw [pow_succ]; omega
      have hs : IsPrimitiveRoot (ω^2) (2^k) :=
        IsPrimitiveRoot.pow (pow_pos (by decide) _) hω (by rw [pow_succ]; omega)
      have hh : ω^(2^k) = -1 :=
        (IsPrimitiveRoot.pow (pow_pos (by decide) _) hω (by rw [pow_succ])).eq_neg_one_of_two_right
      obtain ⟨C, hsize, heval⟩ := ih (ω^2) hs
      let D := ((C.withInputs (evenIndex (2^k))).fanout
        (C.withInputs (oddIndex (2^k)))).butterflies (fun i => ω^i.val)
      have hDsize : D.size ≤ 3*(k+1)*(2^k+2^k) := by
        simp only [D, LinearDAG.butterflies, LinearDAG.size_fanout,
          LinearDAG.size_withInputs]
        nlinarith
      have hDeval : ∀ x, D.eval x = eval (2^k+2^k) ω x := by
        intro x
        dsimp only [D]
        rw [LinearDAG.eval_butterflies]
        simp only [LinearDAG.eval_fanout]
        simp only [Fin.addCases_left, Fin.addCases_right,
          LinearDAG.eval_withInputs, heval]
        exact (eval_split (2^k) ω hh x).symm
      rw [hEq]
      exact ⟨D, hDsize, hDeval⟩

end ExactFourier.RadixTwo

end

section
/-! The uniform scalar-convolution main dependency. All operations are charged;
truncated series and constants may vary with the requested length. -/
namespace ExactFourier.ScalarConvolution
open Polynomial CoefficientTime RadixTwo
open scoped BigOperators

theorem eval_padding (t m : ℕ) (x : Fin t → ℂ) :
    (LinearDAG.wires (padIndex t m)).eval x = (padded x : Fin m → ℂ) := by
  funext i
  rw [LinearDAG.eval_wires]
  by_cases h : i.val < t
  · simp only [padIndex, dite_eq_left h, padded]
    exact @Fin.snoc_castSucc t (fun _ => ℂ) 0 x ⟨i.val,h⟩
  · simp only [padIndex, dite_eq_right h, padded, Fin.snoc_last]

theorem ofFn_padded {t m : ℕ} (htm : t ≤ m) (x : Fin t → ℂ) :
    Polynomial.ofFn m (padded x) = Polynomial.ofFn t x := by
  ext j
  by_cases hj : j < t
  · have hjm : j < m := hj.trans_le htm
    rw [Polynomial.ofFn_coeff_eq_val_of_lt _ hjm,
      Polynomial.ofFn_coeff_eq_val_of_lt _ hj]
    simp [padded, hj]
  · have hjt : t ≤ j := by omega
    rw [Polynomial.ofFn_coeff_eq_zero_of_ge _ hjt]
    by_cases hjm : j < m
    · rw [Polynomial.ofFn_coeff_eq_val_of_lt _ hjm]
      simp [padded, hj]
    · rw [Polynomial.ofFn_coeff_eq_zero_of_ge _ (by omega)]

theorem diagonalDAG_eval {m : ℕ} (c : Fin m → ℂ) (x : Fin m → ℂ) :
    (diagonalDAG c).eval x = fun i => c i * x i := by
  rw [diagonalDAG, LinearDAG.eval_layer]
  funext i
  simp [Gate.eval]

/-- Polynomial convolution on any containing radix-two length. -/
theorem convolution_dag_at_power (k t : ℕ) (ht : 0 < t) (htm : 2*t ≤ 2^k)
    (f : ℂ[X]) (hf : f.natDegree < t) :
    ∃ C : LinearDAG t t, C.size ≤ (6*k+1)*2^k ∧
      ∀ x i, C.eval x i = (f * Polynomial.ofFn t x).coeff i.val := by
  have hm : 0 < 2^k := pow_pos (by decide) _
  let ω := zeta (2^k)
  have hω : IsPrimitiveRoot ω (2^k) :=
    Complex.isPrimitiveRoot_exp _ (Nat.ne_of_gt hm)
  obtain ⟨F, hFsize, hFeval⟩ := exists_fft_dag k ω hω
  obtain ⟨I, hIsize, hIeval⟩ := exists_fft_dag k ω⁻¹ hω.inv
  let c : Fin (2^k) → ℂ := fun i => (2^k : ℂ)⁻¹ * f.eval (ω^i.val)
  let D := I.comp ((diagonalDAG c).comp (F.comp (LinearDAG.wires (padIndex t (2^k)))))
  let out : Fin t → Fin (2^k) := fun i => ⟨i.val, by have := i.isLt; omega⟩
  refine ⟨D.withOutputs out, ?_, ?_⟩
  · change D.size ≤ _
    dsimp only [D, LinearDAG.comp, diagonalDAG, LinearDAG.layer, LinearDAG.wires]
    nlinarith
  · intro x i
    change D.eval x (out i) = _
    dsimp only [D]
    rw [LinearDAG.eval_comp, LinearDAG.eval_comp, LinearDAG.eval_comp,
      eval_padding, hFeval, diagonalDAG_eval, hIeval]
    have hev (j : Fin (2^k)) : eval (2^k) ω (padded x) j =
        (Polynomial.ofFn t x).eval (ω^j.val) := by
      rw [← eval_ofFn, ofFn_padded (by omega)]
    simp_rw [hev]
    have hfg : (f * Polynomial.ofFn t x).natDegree < 2^k := by
      have hx := Polynomial.ofFn_natDegree_lt (by omega : 1 ≤ t) x
      have hh := Polynomial.natDegree_mul_le (p := f) (q := Polynomial.ofFn t x)
      omega
    have hconv := convolution_formula hm ω hω f (Polynomial.ofFn t x) hfg
    simpa [c, out] using congrFun hconv (out i)

/-- Uniform linear-DAG construction, with logarithmic cost independent of coefficients. -/
theorem exists_truncation_dag (t : ℕ) (ht : 0 < t) (f : PowerSeries ℂ) :
    ∃ C : LinearDAG t t, C.size ≤ 52 * t * (Nat.log 2 t + 1) ∧
      ∀ x, C.eval x = (truncMatrix t f).mulVec x := by
  let k := Nat.log 2 t + 2
  have hl := Nat.pow_log_le_self 2 (Nat.ne_of_gt ht)
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) t
  have hsmall : 2*t ≤ 2^k := by
    dsimp [k]
    rw [pow_add]
    simp only [Nat.succ_eq_add_one, pow_add, pow_one] at hu
    norm_num at ⊢
    omega
  have hlarge : 2^k ≤ 4*t := by
    dsimp [k]
    rw [pow_add]
    norm_num
    omega
  have hdeg : (PowerSeries.trunc t f).natDegree < t := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
    exact PowerSeries.natDegree_trunc_lt f s
  obtain ⟨C, hC, hEval⟩ := convolution_dag_at_power k t ht hsmall
    (PowerSeries.trunc t f) hdeg
  refine ⟨C, ?_, ?_⟩
  · calc
      C.size ≤ (6*k+1)*2^k := hC
      _ ≤ (6*k+1)*(4*t) := Nat.mul_le_mul_left _ hlarge
      _ ≤ 52*t*(Nat.log 2 t+1) := by dsimp [k]; nlinarith
  · intro x
    funext i
    rw [hEval]
    rw [← Polynomial.coeff_coe, Polynomial.coe_mul, coeff_mul_truncated]
    simp only [Matrix.mulVec, dotProduct, truncMatrix]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hji : j.val ≤ i.val
    · have hlt : i.val-j.val < t := by have := i.isLt; omega
      simp [hji, PowerSeries.coeff_trunc, hlt,
        Polynomial.ofFn_coeff_eq_val_of_lt _ j.isLt]
    · simp [hji]



theorem price_truncation_nat (p : MatrixPrice) (t : ℕ) (ht : 0 < t)
    (f : PowerSeries ℂ) (hf : PowerSeries.constantCoeff f ≠ 0) :
    p.value (truncMatrix t f) ≤ 627 * (t : ℝ) * (Nat.log 2 t + 1) := by
  obtain ⟨C, hC, hCe⟩ := exists_truncation_dag t ht f
  obtain ⟨D, hD, hDe⟩ := exists_truncation_dag t ht f⁻¹
  have hU := trunc_isUnit t f (isUnit_iff_ne_zero.mpr hf)
  have hInv : ∀ x, D.eval x = (truncMatrix t f)⁻¹.mulVec x := by
    intro x
    rw [truncMatrix_inv t f hf]
    exact hDe x
  have hb := p.twoWay_DAG_bound (truncMatrix t f) hU C D hCe hInv
  have hc' : (C.size : ℝ) ≤ 52 * (t : ℝ) * (Nat.log 2 t + 1) := by exact_mod_cast hC
  have hd' : (D.size : ℝ) ≤ 52 * (t : ℝ) * (Nat.log 2 t + 1) := by exact_mod_cast hD
  have ht' : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hl' : (0 : ℝ) ≤ Nat.log 2 t := Nat.cast_nonneg _
  nlinarith

/-- The literal O(t log(2t)) estimate, with one absolute constant, uniform in f and t. -/
theorem price_truncation (p : MatrixPrice) (t : ℕ) (ht : 0 < t)
    (f : PowerSeries ℂ) (hf : PowerSeries.constantCoeff f ≠ 0) :
    p.value (truncMatrix t f) ≤ (627 / Real.log 2) * (t : ℝ) * Real.log (2*t) := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hp : (2 : ℝ) ^ Nat.log 2 t ≤ t := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt ht)
  have hl : (Nat.log 2 t : ℝ) * Real.log 2 ≤ Real.log t := by
    simpa only [Real.log_pow] using Real.log_le_log (pow_pos (by norm_num : (0 : ℝ)<2) _) hp
  have hb : (Nat.log 2 t : ℝ)+1 ≤ Real.log (2*t) / Real.log 2 := by
    apply (le_div_iff₀ h2).mpr
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt ht')]
    linarith
  calc
    p.value (truncMatrix t f) ≤ 627*(t : ℝ)*(Nat.log 2 t+1) :=
      price_truncation_nat p t ht f hf
    _ ≤ 627*(t : ℝ)*(Real.log (2*t) / Real.log 2) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (627 / Real.log 2) * (t : ℝ) * Real.log (2*t) := by ring

end ExactFourier.ScalarConvolution

end

section
/-! Unsigned scalar preprocessing and exact elimination of the cleared
initial-state response, using triangular monotonicity only. -/
namespace ExactFourier
open scoped Kronecker
open CoefficientTime TensorTools
namespace CoefficientTime
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem blockTrunc_smul_one (t : ℕ) (q : PowerSeries ℂ) :
    blockTruncHom t (q • (1 : Matrix α α (PowerSeries ℂ))) =
      truncMatrix t q ⊗ₖ (1 : Matrix α α ℂ) := by
  ext i j
  by_cases h : i.2=j.2 <;> by_cases ht : j.1.val ≤ i.1.val <;>
    simp [blockTruncHom_apply,truncMatrix,Matrix.kroneckerMap_apply,Matrix.one_apply,h,ht]

theorem scalar_correction
    {α : Type} {β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (H : Matrix α α (PowerSeries ℂ))
    (E Q : Matrix α β (PowerSeries ℂ)) (q : PowerSeries ℂ)
    (hq : PowerSeries.constantCoeff q ≠ 0) (hQ : H*Q=q•E) (t : ℕ) :
    blockTruncHom t H * (truncMatrix t q⁻¹ ⊗ₖ (1 : Matrix α α ℂ)) *
      coefficientColumns t Q = coefficientColumns t E := by
  rw [← blockTrunc_smul_one,← map_mul,blocks_mul_columns,
    Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hQ,smul_smul,
    PowerSeries.inv_mul_cancel _ hq,one_smul]

end CoefficientTime
namespace MatrixPrice
variable (p : MatrixPrice) {α β : Type} [Fintype α] [Fintype β]
  [DecidableEq α] [DecidableEq β]

theorem eliminate_series (H : Matrix α α (PowerSeries ℂ))
    (E Q : Matrix α β (PowerSeries ℂ)) (q : PowerSeries ℂ) (t : ℕ)
    (K : Matrix ((Fin t × α) ⊕ β) ((Fin t × α) ⊕ β) ℂ)
    (hK : IsUnit K) (hH : IsUnit (H.map PowerSeries.constantCoeff))
    (hdata : K.toBlocks₁₁=blockTruncHom t H)
    (hstate : K.toBlocks₁₂=coefficientColumns t E)
    (hq : PowerSeries.constantCoeff q ≠ 0) (hQ : H*Q=q•E) :
    p.value (blockTruncHom t H) ≤ p.value K +
      2*(Fintype.card α : ℝ)*p.value (truncMatrix t q⁻¹) +
      p.value (rectangularShear (coefficientColumns t Q)) := by
  have hqi : PowerSeries.constantCoeff q⁻¹ ≠ 0 := by simpa using inv_ne_zero hq
  have hP := trunc_isUnit t q⁻¹ (isUnit_iff_ne_zero.mpr hqi)
  have he : Matrix.fromBlocks (blockTruncHom t H) (coefficientColumns t E)
      K.toBlocks₂₁ K.toBlocks₂₂ = K := by rw [← hdata,← hstate]; exact Matrix.fromBlocks_toBlocks K
  have h := p.eliminate_top_right (blockTruncHom t H)
    (truncMatrix t q⁻¹ ⊗ₖ (1 : Matrix α α ℂ)) (coefficientColumns t E) (coefficientColumns t Q)
    K.toBlocks₂₁ K.toBlocks₂₂ (he.symm ▸ hK) (blockTrunc_isUnit t H hH)
    (unit_tensor _ _ hP isUnit_one) (scalar_correction H E Q q hq hQ t)
  rw [he,p.tensor _ _ hP isUnit_one,p.one] at h
  simpa only [mul_zero,add_zero,mul_assoc] using h

end MatrixPrice
end ExactFourier

end

section
namespace ExactFourier
open scoped Kronecker
open TensorAxis CoefficientTime PolynomialDAG
namespace Cascade
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem q_constant (M : Matrix α α ℂ) (C : Matrix α β ℂ)
    (B : Matrix β α ℂ) (D : Matrix β β ℂ) (hM : IsUnit M) (k : ℕ) :
    PowerSeries.constantCoeff (CellPoly.ps ((CellPoly.b M C B D)^k)) ≠ 0 := by
  have hd : M.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hM)
  simpa [Polynomial.coeff_zero_eq_eval_zero] using pow_ne_zero k hd

theorem coefficients_eq_columns {σ ρ : Type} [Fintype σ] [Fintype ρ]
    (Q : Matrix σ ρ (Polynomial ℂ)) (t : ℕ) :
    coefficients Q t = coefficientColumns t (Q.map CellPoly.ps) := by
  ext i j
  simp [coefficients,coefficientColumns]

theorem uniform_bound (p : MatrixPrice) (M : Matrix α α ℂ) (C : Matrix α β ℂ)
    (B : Matrix β α ℂ) (D : Matrix β β ℂ) (hM : IsUnit M)
    (hK : IsUnit (Matrix.fromBlocks M C B D)) :
    ∃ CK : ℝ, 0 ≤ CK ∧ ∀ k t : ℕ, 0 < t →
      p.value (blockTruncHom t (power (CellSeries.transfer M C B D) k)) ≤
      (t : ℝ)*Fintype.card (Fibers α k)*p.value (Matrix.fromBlocks M C B D) +
      CK*((Fintype.card α : ℝ)^k*t*Real.log (2*t) + (k+1:ℝ)^3*Fintype.card α^k) := by
  obtain ⟨A,hA⟩ := exists_cleared_coeff_dag (CellPoly.b M C B D) (CellPoly.L M C B D) (CellPoly.T M C B D)
  let CK : ℝ := 1256 / Real.log 2 + 8*A
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨CK,by dsimp [CK]; positivity,?_⟩
  intro k t ht
  let H := power (CellSeries.transfer M C B D) k
  let E := response (CellSeries.transfer M C B D) (CellSeries.state C D) k
  let Q := cleared (CellPoly.b M C B D) (CellPoly.L M C B D) (CellPoly.T M C B D) k
  let q := CellPoly.ps ((CellPoly.b M C B D)^k)
  have hH : IsUnit (H.map PowerSeries.constantCoeff) := by
    dsimp only [H]
    rw [map_power,CellSeries.constant_transfer]
    exact unit_power M hM k
  have hq : PowerSeries.constantCoeff q ≠ 0 := q_constant M C B D hM k
  have hqi : PowerSeries.constantCoeff q⁻¹ ≠ 0 := by simpa using inv_ne_zero hq
  have helim := p.eliminate_series H E (Q.map CellPoly.ps) q t
    (run (Matrix.fromBlocks M C B D) t k) (unit _ hK t k) hH
    (data_block M C B D t k) (state_block M C B D t k) hq (cell_clearing M C B D k)
  obtain ⟨cq,hcq,heq⟩ := hA k t
  rw [coefficients_eq_columns] at heq
  have hshear := cq.shear_price p (coefficientColumns t (Q.map CellPoly.ps)) heq
  have hcq' : (cq.size : ℝ) ≤ (A : ℝ)*(k+1:ℝ)^3*Fintype.card α^k := by exact_mod_cast hcq
  have hprice := price p (Matrix.fromBlocks M C B D) hK t k
  have hp := ScalarConvolution.price_truncation p t ht q⁻¹ hqi
  have hN : (0:ℝ) ≤ Fintype.card (Space α k) := Nat.cast_nonneg _
  have hp' := mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ 2*Fintype.card (Space α k))
  rw [Fintype.card_prod,Fintype.card_fin,card_space] at hshear
  rw [card_space] at helim hp'
  push_cast at helim hshear hp'
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hlog : Real.log 2 ≤ Real.log (2*(t : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
  have hlog' : 1 ≤ Real.log (2*(t : ℝ)) / Real.log 2 := (le_div_iff₀ hl2).mpr (by simpa using hlog)
  have htn : (0:ℝ) ≤ (Fintype.card α : ℝ)^k*t := by positivity
  have hpad := mul_le_mul_of_nonneg_left hlog' (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) htn)
  have hlognn : 0 ≤ (Fintype.card α : ℝ)^k*t*Real.log (2*t) :=
    mul_nonneg htn (hl2.le.trans hlog)
  have hpoly : 0 ≤ (k+1:ℝ)^3*(Fintype.card α : ℝ)^k := by positivity
  change p.value (blockTruncHom t H) ≤ _
  dsimp [CK]
  have hdiv : (0:ℝ) ≤ 1256/Real.log 2 := by positivity
  have hAcross : 0 ≤ 8*(A:ℝ)*((Fintype.card α : ℝ)^k*t*Real.log (2*t)) := by positivity
  have hCcross := mul_nonneg hdiv hpoly
  simp only [div_eq_mul_inv] at hp' hpad hCcross ⊢
  nlinarith only [helim,hshear,hcq',hprice,hp',hpad,hAcross,hCcross]

end Cascade
end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.Boundary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier.Boundary
open Polynomial
open scoped BigOperators

/-- Inputs strictly before the final d times do not cross the coefficient boundary. -/
theorem prefix_quotient_zero (ℓ f : ℂ[X]) (hℓ : ℓ.Monic)
    {d t b : ℕ} (ht : ℓ.natDegree = t) (hf : f.natDegree ≤ d) (hb : b + d < t) :
    (f * X ^ b) /ₘ ℓ = 0 := by
  apply (divByMonic_eq_zero_iff hℓ).mpr
  rw [degree_eq_natDegree hℓ.ne_zero, ht]
  apply (degree_le_natDegree).trans_lt
  exact_mod_cast (calc
    (f * X ^ b).natDegree ≤ f.natDegree + (X ^ b : ℂ[X]).natDegree := natDegree_mul_le
    _ ≤ d + b := by simpa using Nat.add_le_add_right hf b
    _ < t := by omega)

/-- The quotient, with sign reversed, has strictly fewer than d coefficients. -/
theorem quotient_degree_lt (ℓ f : ℂ[X]) (hℓ : ℓ.Monic)
    {d t b : ℕ} (ht : ℓ.natDegree = t) (hd : 0 < d)
    (hf : f.natDegree ≤ d) (hb : b < t) :
    ((f * X ^ b) /ₘ ℓ).natDegree < d := by
  rw [natDegree_divByMonic _ hℓ, ht]
  have h : (f * X ^ b).natDegree ≤ d + b := by
    exact natDegree_mul_le.trans (by simpa using Nat.add_le_add_right hf b)
  omega

/-- Exact division of a shifted matrix entry. This keeps the generator coefficients
on the left, ready for the ordered J_i*G_j matrix formula. -/
theorem quotient_shift_expansion (ℓ f : ℂ[X]) (hℓ : ℓ.Monic)
    {d : ℕ} (hf : f.natDegree ≤ d) (b : ℕ) :
    (f * X ^ b) /ₘ ℓ =
      ∑ j ∈ Finset.range (d + 1), f.coeff j • ((X ^ (b + j) : ℂ[X]) /ₘ ℓ) := by
  have hF : f * X ^ b =
      ∑ j ∈ Finset.range (d + 1), f.coeff j • (X ^ (b + j) : ℂ[X]) := by
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow' (n := d+1) (by omega)]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [smul_eq_C_mul, mul_assoc, ← pow_add, Nat.add_comm j b]
  change quotientLinear ℓ hℓ (f * X ^ b) = _
  rw [hF, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp

/-- Entrywise modulus reduction differs from time truncation by minus the modulus
 times precisely the quotient above. No bounds on coefficients are imposed. -/
theorem boundary_difference (ℓ f : ℂ[X]) (b : ℕ) :
    (f * X ^ b) %ₘ ℓ - f * X ^ b = -ℓ * ((f * X ^ b) /ₘ ℓ) := by
  rw [modByMonic_eq_sub_mul_div]
  ring

theorem polynomial_ordered_expansion (η ℓ f g : ℂ[X]) (hℓ : ℓ.Monic)
    {d e : ℕ} (hg : g.natDegree ≤ d) (hf : f.natDegree ≤ e) (b : ℕ) :
    η * f * (-((g * X ^ b) /ₘ ℓ)) =
      ∑ i ∈ Finset.range (e+1), ∑ j ∈ Finset.range (d+1),
        (f.coeff i * g.coeff j) • (-(η * X ^ i * ((X ^ (b+j) : ℂ[X]) /ₘ ℓ))) := by
  rw [quotient_shift_expansion ℓ g hℓ hg]
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow' (n := e+1) (by omega)]
  simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_neg_distrib,
    mul_neg, smul_eq_C_mul]
  apply congrArg Neg.neg
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_mul]
  ring

/-- Exact ordered-span part of the coefficient-boundary comparison. There is no
commutation hypothesis on any pair of spatial coefficient matrices. -/
theorem ordered_span {ι : Type} [Fintype ι] (η ℓ : ℂ[X]) (hℓ : ℓ.Monic)
    (J G : Matrix ι ι ℂ[X]) {d e : ℕ}
    (hG : ∀ u v, (G u v).natDegree ≤ d)
    (hJ : ∀ u v, (J u v).natDegree ≤ e) (a b : ℕ) :
    coefficientMatrix (weightedCorrection η ℓ J G b) a =
      ∑ i ∈ Finset.range (e+1), ∑ j ∈ Finset.range (d+1),
        orderedWeight η ℓ a b i j • (coefficientMatrix J i * coefficientMatrix G j) := by
  classical
  ext u v
  simp only [coefficientMatrix, weightedCorrection, finsetSum_coeff,
    polynomial_ordered_expansion η ℓ _ _ hℓ (hG _ _) (hJ _ _) b,
    coeff_smul, coeff_neg]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply,
    coefficientMatrix, orderedWeight, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro x hx
  ring

/-- The prefix correction J*v has no coefficients at times a>=e+d. -/
theorem prefix_row_vanishes {ι : Type} [Fintype ι] (ℓ : ℂ[X]) (hℓ : ℓ.Monic)
    (J G : Matrix ι ι ℂ[X]) {d e t a b : ℕ}
    (ht : ℓ.natDegree = t) (hd : 0 < d)
    (hG : ∀ u v, (G u v).natDegree ≤ d)
    (hJ : ∀ u v, (J u v).natDegree ≤ e)
    (hb : b < t) (ha : e+d ≤ a) :
    coefficientMatrix (weightedCorrection 1 ℓ J G b) a = 0 := by
  classical
  ext u v
  simp only [coefficientMatrix, weightedCorrection, finsetSum_coeff, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro x hx
  apply coeff_eq_zero_of_natDegree_lt
  rw [one_mul]
  have hq := quotient_degree_lt ℓ (G x v) hℓ ht hd (hG _ _) hb
  have hj := hJ u x
  have hp := natDegree_mul_le (p := J u x) (q := -((G x v * X ^ b) /ₘ ℓ))
  rw [natDegree_neg] at hp
  omega

/-- No weighted correction has an input column before the suffix. -/
theorem weightedCorrection_prefix_zero {ι : Type} [Fintype ι]
    (η ℓ : ℂ[X]) (hℓ : ℓ.Monic) (J G : Matrix ι ι ℂ[X]) {d t b : ℕ}
    (ht : ℓ.natDegree = t) (hG : ∀ u v, (G u v).natDegree ≤ d)
    (hb : b+d < t) : weightedCorrection η ℓ J G b = 0 := by
  classical
  funext u v
  simp only [weightedCorrection, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro x hx
  rw [prefix_quotient_zero ℓ (G x v) hℓ ht (hG _ _) hb]
  simp

theorem activeCorrection_column_support {ι : Type} [Fintype ι]
    (t d : ℕ) (η ℓ : ℂ[X]) (hℓ : ℓ.Monic) (J G : Matrix ι ι ℂ[X])
    (ht : ℓ.natDegree = t) (hG : ∀ u v, (G u v).natDegree ≤ d)
    (a b : Fin t × ι) (hb : b.1.val < t-d) :
    activeCorrection t d η ℓ J G a b = 0 := by
  have hb' : b.1.val+d < t := by omega
  simp only [activeCorrection]
  rw [weightedCorrection_prefix_zero 1 ℓ hℓ J G ht hG hb',
    weightedCorrection_prefix_zero η ℓ hℓ J G ht hG hb']
  simp

theorem activeCorrection_row_support {ι : Type} [Fintype ι]
    (t d e : ℕ) (η ℓ : ℂ[X]) (hℓ : ℓ.Monic) (J G : Matrix ι ι ℂ[X])
    (ht : ℓ.natDegree = t) (hd : 0<d)
    (hG : ∀ u v, (G u v).natDegree ≤ d)
    (hJ : ∀ u v, (J u v).natDegree ≤ e)
    (a b : Fin t × ι) (ha : ¬ActiveTime t d e a.1.val) :
    activeCorrection t d η ℓ J G a b = 0 := by
  have ha' : a.1.val < t-d := by unfold ActiveTime at ha; omega
  have ha'' : e+d ≤ a.1.val := by unfold ActiveTime at ha; omega
  rw [activeCorrection, ite_eq_left ha']
  have hh := congrFun (congrFun (prefix_row_vanishes ℓ hℓ J G ht hd hG hJ
    b.1.isLt ha'') a.2) b.2
  exact hh

end ExactFourier.Boundary

end

section
/-! Literal relation between modulus multiplication and the supported correction.
This is the missing interface at 06-feedback:86--196, not an assumed theorem.
Noncommutative coefficient matrices remain ordered J_i G_j. -/
namespace ExactFourier.Boundary
open Polynomial
open CoefficientTime
open scoped Kronecker BigOperators

theorem timeMatrix_eq_trunc {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ℕ) (G : Matrix ι ι ℂ[X]) :
    timeMatrix t G = blockTruncHom t (seriesMatrix G) := by
  ext a b
  simp only [timeMatrix, coeff_mul_X_pow', blockTruncHom_apply, seriesMatrix_apply,
    Polynomial.coeff_coe]

/-- The exact remainder-minus-truncation map: minus the quotient times ℓ. -/
theorem difference_eq_columns {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ℕ) (ℓ : ℂ[X]) (G : Matrix ι ι ℂ[X]) :
    modulusMatrix t ℓ G - timeMatrix t G =
      coefficientColumns t ((ℓ : PowerSeries ℂ) • quotientColumns t ℓ G) := by
  ext a b
  change (((G a.2 b.2 * X^b.1.val) %ₘ ℓ).coeff a.1.val -
    (G a.2 b.2 * X^b.1.val).coeff a.1.val) =
    PowerSeries.coeff a.1.val ((ℓ : PowerSeries ℂ) *
      ((-((G a.2 b.2 * X^b.1.val) /ₘ ℓ) : ℂ[X]) : PowerSeries ℂ))
  rw [← coeff_sub, boundary_difference]
  rw [← Polynomial.coe_mul, Polynomial.coeff_coe]
  congr 1
  ring_nf

/-- The polynomial adjugate/denominator identity gives the TRUE inverse, before
any support reduction. This is not an inverse evaluation assumption. -/
theorem timeMatrix_inverse {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ℕ) (u : ℂ[X]) (G J : Matrix ι ι ℂ[X])
    (hu : u.coeff 0 ≠ 0) (hGJ : G * J = Matrix.scalar ι u) :
    (timeMatrix t G)⁻¹ =
      blockTruncHom t ((u : PowerSeries ℂ)⁻¹ • seriesMatrix J) := by
  apply Matrix.inv_eq_right_inv
  rw [timeMatrix_eq_trunc, ← map_mul, Matrix.mul_smul, ← map_mul, hGJ]
  have hu' : PowerSeries.constantCoeff (u : PowerSeries ℂ) ≠ 0 := by simpa using hu
  have hs : (u : PowerSeries ℂ)⁻¹ • seriesMatrix (Matrix.scalar ι u) = 1 := by
    apply Matrix.ext
    intro i j
    by_cases hij : i=j
    · subst j
      simpa [Matrix.smul_apply, Matrix.scalar_apply, Matrix.diagonal_apply] using
        PowerSeries.inv_mul_cancel (u : PowerSeries ℂ) hu'
    · simp [Matrix.smul_apply, Matrix.scalar_apply, hij]
  rw [hs, map_one]

/-- The relative correction is the coefficient map of (ℓ/u) J v, with the
quotient sign included in v. -/
theorem inverse_mul_difference {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ℕ) (u ℓ : ℂ[X]) (G J : Matrix ι ι ℂ[X])
    (hu : u.coeff 0 ≠ 0) (hGJ : G * J = Matrix.scalar ι u) :
    (timeMatrix t G)⁻¹ * (modulusMatrix t ℓ G - timeMatrix t G) =
      coefficientColumns t (((ℓ : PowerSeries ℂ) * (u : PowerSeries ℂ)⁻¹) •
        (seriesMatrix J * quotientColumns t ℓ G)) := by
  rw [timeMatrix_inverse t u G J hu hGJ, difference_eq_columns,
    blocks_mul_columns, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [mul_comm (u : PowerSeries ℂ)⁻¹]

/-- A prefix-only scalar convolution cancels the denominator on early rows, and
literally leaves the late rows unchanged. -/
theorem prefix_scalar_cancels {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (t T : ℕ) (f η : PowerSeries ℂ) (hfη : f*η=1)
    (V : Matrix ι κ (PowerSeries ℂ)) (a : Fin t × ι) (b : κ) :
    ((prefixScalar t T f ⊗ₖ (1 : Matrix ι ι ℂ)) *
      coefficientColumns t (η • V)) a b =
        if a.1.val < T then PowerSeries.coeff a.1.val (V a.2 b)
        else PowerSeries.coeff a.1.val (η * V a.2 b) := by
  rw [prefix_mul_columns]
  simp only [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, hfη, one_mul]

end ExactFourier.Boundary

namespace ExactFourier.Boundary
open Polynomial CoefficientTime
open scoped Kronecker BigOperators

/-- Coefficients below t cannot see the discarded tail of a scalar series. -/
theorem coeff_trunc_mul_series (t : ℕ) (η V : PowerSeries ℂ) (a : Fin t) :
    PowerSeries.coeff a.val (((PowerSeries.trunc t η : ℂ[X]) : PowerSeries ℂ) * V) =
      PowerSeries.coeff a.val (η*V) := by
  rw [coeff_mul_truncated _ _ a, coeff_mul_truncated _ _ a]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hka : k.val ≤ a.val
  · have hat : a.val-k.val < t := by have := a.isLt; omega
    simp [hka, PowerSeries.coeff_trunc, hat]
  · simp [hka]

/-- Converting the finite polynomial ordered generator formula to series changes
neither matrix order nor the sign of the quotient. -/
theorem weightedCorrection_series {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ℕ) (η ℓ : ℂ[X]) (J G : Matrix ι ι ℂ[X])
    (i : ι) (b : Fin t × ι) :
    (((weightedCorrection η ℓ J G b.1.val) i b.2 : ℂ[X]) : PowerSeries ℂ) =
      (η : PowerSeries ℂ) * (seriesMatrix J * quotientColumns t ℓ G) i b := by
  simp only [weightedCorrection, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, map_mul,
    Matrix.mul_apply, seriesMatrix_apply, quotientColumns, Finset.mul_sum, mul_assoc]

/-- The finite polynomial η used in the ordered-span certificate is exactly the
first t coefficients of ℓ/u; no truncation error survives in any output row. -/
theorem weightedCorrection_trunc_coeff {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ℕ) (η : PowerSeries ℂ) (ℓ : ℂ[X]) (J G : Matrix ι ι ℂ[X])
    (a b : Fin t × ι) :
    (weightedCorrection (PowerSeries.trunc t η) ℓ J G b.1.val a.2 b.2).coeff a.1.val =
      PowerSeries.coeff a.1.val (η * (seriesMatrix J * quotientColumns t ℓ G) a.2 b) := by
  rw [← Polynomial.coeff_coe, weightedCorrection_series]
  exact coeff_trunc_mul_series t η _ a.1

/-- Quotient columns vanish on the whole coefficient prefix, not merely on an
assumed active direct summand. -/
theorem quotientColumns_prefix_zero {ι : Type} (t d : ℕ) (ℓ : ℂ[X])
    (hℓ : ℓ.Monic) (ht : ℓ.natDegree=t) (G : Matrix ι ι ℂ[X])
    (hG : ∀ i j, (G i j).natDegree ≤ d) (i : ι) (b : Fin t × ι)
    (hb : b.1.val < t-d) : quotientColumns t ℓ G i b = 0 := by
  have hb' : b.1.val+d<t := by omega
  simp only [quotientColumns, prefix_quotient_zero ℓ _ hℓ ht (hG _ _) hb',
    neg_zero, Polynomial.coe_zero]

/-- The actual relative map I+S is fixed on its right by every prefix map. -/
theorem inverse_difference_prefix_zero {ι : Type} [Fintype ι] [DecidableEq ι]
    (t d : ℕ) (u ℓ : ℂ[X]) (G J : Matrix ι ι ℂ[X])
    (hu : u.coeff 0 ≠ 0) (hGJ : G*J=Matrix.scalar ι u)
    (hℓ : ℓ.Monic) (ht : ℓ.natDegree=t) (hG : ∀ i j, (G i j).natDegree ≤ d)
    (a b : Fin t × ι) (hb : b.1.val < t-d) :
    ((timeMatrix t G)⁻¹ * (modulusMatrix t ℓ G - timeMatrix t G)) a b = 0 := by
  rw [inverse_mul_difference t u ℓ G J hu hGJ]
  simp only [coefficientColumns, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  simp only [quotientColumns_prefix_zero t d ℓ hℓ ht G hG _ b hb, mul_zero,
    Finset.sum_const_zero, map_zero]

/-- Premultiplication of the literal relative correction gives exactly the
previously certified finite activeCorrection matrix. -/
theorem prefix_mul_inverse_difference {ι : Type} [Fintype ι] [DecidableEq ι]
    (t d : ℕ) (u ℓ : ℂ[X]) (G J : Matrix ι ι ℂ[X])
    (hu : u.coeff 0 ≠ 0) (hℓ0 : ℓ.coeff 0 ≠ 0)
    (hGJ : G*J=Matrix.scalar ι u) :
    (prefixScalar t (t-d) ((u : PowerSeries ℂ) * (ℓ : PowerSeries ℂ)⁻¹) ⊗ₖ
      (1 : Matrix ι ι ℂ)) *
      ((timeMatrix t G)⁻¹ * (modulusMatrix t ℓ G - timeMatrix t G)) =
        activeCorrection t d
          (PowerSeries.trunc t ((ℓ : PowerSeries ℂ) * (u : PowerSeries ℂ)⁻¹)) ℓ J G := by
  have hu' : PowerSeries.constantCoeff (u : PowerSeries ℂ) ≠ 0 := by simpa using hu
  have hℓ' : PowerSeries.constantCoeff (ℓ : PowerSeries ℂ) ≠ 0 := by simpa using hℓ0
  have hic : ((u : PowerSeries ℂ) * (ℓ : PowerSeries ℂ)⁻¹) *
      ((ℓ : PowerSeries ℂ) * (u : PowerSeries ℂ)⁻¹) = 1 := by
    calc
      _ = ((u : PowerSeries ℂ)*(u : PowerSeries ℂ)⁻¹) *
          ((ℓ : PowerSeries ℂ)⁻¹*(ℓ : PowerSeries ℂ)) := by ring
      _ = 1 := by rw [PowerSeries.mul_inv_cancel _ hu', PowerSeries.inv_mul_cancel _ hℓ', one_mul]
  rw [inverse_mul_difference t u ℓ G J hu hGJ]
  ext a b
  rw [prefix_scalar_cancels _ _ _ _ hic]
  rw [activeCorrection]
  split_ifs with ha
  · rw [← Polynomial.coeff_coe, weightedCorrection_series]
    simp
  · exact (weightedCorrection_trunc_coeff t _ ℓ J G a b).symm

end ExactFourier.Boundary

namespace ExactFourier.Boundary
open Polynomial CoefficientTime
open scoped Kronecker BigOperators

theorem prefix_conjugated_relative_map {ι : Type} [Fintype ι] [DecidableEq ι]
    (t d : ℕ) (u ℓ : ℂ[X]) (G J : Matrix ι ι ℂ[X])
    (hu : u.coeff 0 ≠ 0) (hℓ0 : ℓ.coeff 0 ≠ 0)
    (hGJ : G*J=Matrix.scalar ι u)
    (hG0 : IsUnit (G.map (fun f => f.coeff 0)))
    (hℓ : ℓ.Monic) (ht : ℓ.natDegree=t) (hG : ∀ i j, (G i j).natDegree ≤ d) :
    let P := prefixScalar t (t-d) ((u : PowerSeries ℂ)*(ℓ : PowerSeries ℂ)⁻¹) ⊗ₖ
      (1 : Matrix ι ι ℂ)
    P * ((timeMatrix t G)⁻¹ * modulusMatrix t ℓ G) * P⁻¹ =
      1 + activeCorrection t d
        (PowerSeries.trunc t ((ℓ : PowerSeries ℂ)*(u : PowerSeries ℂ)⁻¹)) ℓ J G := by
  let f : PowerSeries ℂ := (u : PowerSeries ℂ)*(ℓ : PowerSeries ℂ)⁻¹
  let η : PowerSeries ℂ := (ℓ : PowerSeries ℂ)*(u : PowerSeries ℂ)⁻¹
  let P := prefixScalar t (t-d) f ⊗ₖ (1 : Matrix ι ι ℂ)
  let Q := prefixScalar t (t-d) η ⊗ₖ (1 : Matrix ι ι ℂ)
  let S := (timeMatrix t G)⁻¹ * (modulusMatrix t ℓ G-timeMatrix t G)
  have hA : IsUnit (timeMatrix t G) := by
    rw [timeMatrix_eq_trunc]
    apply blockTrunc_isUnit
    exact hG0
  have hrel : (timeMatrix t G)⁻¹ * modulusMatrix t ℓ G = 1+S := by
    dsimp only [S]
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA)]
    abel
  have hu' : PowerSeries.constantCoeff (u : PowerSeries ℂ) ≠ 0 := by simpa using hu
  have hℓ' : PowerSeries.constantCoeff (ℓ : PowerSeries ℂ) ≠ 0 := by simpa using hℓ0
  have hfη : f*η=1 := by
    calc
      f*η = ((u : PowerSeries ℂ)*(u : PowerSeries ℂ)⁻¹) *
          ((ℓ : PowerSeries ℂ)⁻¹*(ℓ : PowerSeries ℂ)) := by dsimp [f, η]; ring
      _ = 1 := by rw [PowerSeries.mul_inv_cancel _ hu', PowerSeries.inv_mul_cancel _ hℓ', one_mul]
  have hPQ : P*Q=1 := by
    dsimp only [P, Q]
    rw [← Matrix.mul_kronecker_mul, ← prefixScalar_mul, hfη, prefixScalar_one]
    simp
  have hPinv : P⁻¹=Q := Matrix.inv_eq_right_inv hPQ
  have hSQ : S*Q=S := zero_prefix_columns_mul t (t-d) η S
    (fun a b hb => inverse_difference_prefix_zero t d u ℓ G J hu hGJ hℓ ht hG a b hb)
  change P * ((timeMatrix t G)⁻¹ * modulusMatrix t ℓ G) * P⁻¹ = _
  calc
    _ = P*(1+S)*Q := by rw [hrel, hPinv]
    _ = P*Q+P*(S*Q) := by noncomm_ring
    _ = 1+P*S := by rw [hPQ, hSQ]
    _ = _ := by rw [prefix_mul_inverse_difference t d u ℓ G J hu hℓ0 hGJ]

end ExactFourier.Boundary

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.CascadeLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/-! The real limit used by the cascade-to-corner argument. Only the fixed real
prices are compared; no continuity of a price functional is used. -/
namespace ExactFourier
open Filter Topology

theorem cascadeError_tendsto : Tendsto cascadeError atTop (𝓝 0) := by
  have h1 : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun m : ℕ => (m:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have hi1 : Tendsto (fun m : ℕ => 1/((m:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h1
  have hi2 : Tendsto (fun m : ℕ => 1/((m:ℝ)+2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h2
  have hl : Tendsto (fun m : ℕ => Real.log ((m:ℝ)+2)/((m:ℝ)+2)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp h2
  have ha := (hi1.const_mul (Real.log 2)).add
    ((hl.mul ((tendsto_const_nhds (x := (1:ℝ))).add hi1)).const_mul 4)
  have hb := ha.add (hi2.mul hi1)
  simp only [mul_zero,zero_mul,add_zero] at hb
  convert hb using 1
  funext m
  have hn1 : (m:ℝ)+1 ≠ 0 := by positivity
  have hn2 : (m:ℝ)+2 ≠ 0 := by positivity
  dsimp [cascadeError]
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (pow_ne_zero _ hn2),Real.log_pow]
  field_simp
  ring

theorem fixed_price_of_cascade (x y C : ℝ)
    (h : ∀ k t : ℕ, 0 < k → 0 < t →
      (t:ℝ)*k*(x-y) ≤ C*((t:ℝ)*Real.log (2*t)+(k+1:ℝ)^3)) : x ≤ y := by
  have he (m : ℕ) : x-y ≤ C*cascadeError m := by
    have hh := h (m+1) ((m+2)^4) (by omega) (by positivity)
    push_cast at hh
    have ht : 0 < ((m:ℝ)+2)^4*((m:ℝ)+1) := by positivity
    have hh' : x-y ≤ (C*(((m:ℝ)+2)^4*Real.log (2*((m:ℝ)+2)^4)+((m:ℝ)+2)^3)) / (((m:ℝ)+2)^4*((m:ℝ)+1)) :=
      (le_div_iff₀ ht).mpr (by nlinarith only [hh])
    convert hh' using 1 ; dsimp [cascadeError] ; field_simp
  have hh := ge_of_tendsto (cascadeError_tendsto.const_mul C) (Filter.Eventually.of_forall he)
  have : x-y ≤ 0 := by simpa using hh
  linarith

end ExactFourier

end

section
/-! Invertible corners in block form, obtained from the exact uniform cascade,
not by deleting paid coordinates or assuming price continuity. -/
namespace ExactFourier
open TensorAxis CoefficientTime
namespace MatrixPrice
variable (p : MatrixPrice)
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem corner_block (M : Matrix α α ℂ) (C : Matrix α β ℂ)
    (B : Matrix β α ℂ) (D : Matrix β β ℂ) (hM : IsUnit M)
    (hK : IsUnit (Matrix.fromBlocks M C B D)) :
    p.value M ≤ p.value (Matrix.fromBlocks M C B D) := by
  by_cases hn : Fintype.card α = 0
  · have : IsEmpty α := Fintype.card_eq_zero_iff.mp hn
    have he : M = 1 := by ext i; exact isEmptyElim i
    rw [he,p.one]
    exact p.nonneg _ (he ▸ hK)
  obtain ⟨C₀,hC₀,hbound⟩ := Cascade.uniform_bound p M C B D hM hK
  apply fixed_price_of_cascade (p.value M) (p.value (Matrix.fromBlocks M C B D))
    (C₀ * Fintype.card α)
  intro k t hk ht
  have hH : IsUnit ((power (CellSeries.transfer M C B D) k).map PowerSeries.constantCoeff) := by
    rw [map_power,CellSeries.constant_transfer]
    exact unit_power M hM k
  have hlo := p.trunc_lower_bound t (power (CellSeries.transfer M C B D) k) hH
  rw [map_power,CellSeries.constant_transfer,price_power p M hM] at hlo
  have hupper := hbound k t ht
  have hboth := hlo.trans hupper
  have hm := mul_le_mul_of_nonneg_right hboth (Nat.cast_nonneg (Fintype.card α) : (0:ℝ) ≤ _)
  have hrel : (Fintype.card (Fibers α k) : ℝ)*Fintype.card α =
      (k:ℝ)*(Fintype.card α : ℝ)^k := by
    have hh := Triangular.calls_card_relation (β := α) k
    change Fintype.card (Fibers α k) * Fintype.card α = k * Fintype.card (Space α k) at hh
    rw [card_space] at hh
    exact_mod_cast hh
  have hN : 0 < (Fintype.card α : ℝ)^k := pow_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) k
  apply (mul_le_mul_iff_right₀ hN).mp
  have ha := congrArg (fun a : ℝ => (t:ℝ)*a*p.value M) hrel
  have hb := congrArg (fun a : ℝ => (t:ℝ)*a*p.value (Matrix.fromBlocks M C B D)) hrel
  nlinarith only [hm,ha,hb]

end MatrixPrice
end ExactFourier

end

section
/-! Literal arbitrary invertible square submatrix theorem, and its one-way DAG
corollary. Independent permutations use only the standing monomial law. -/
namespace ExactFourier
namespace MatrixPrice
variable (p : MatrixPrice)
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem submatrix_equiv (A : Matrix ι ι ℂ) (hA : IsUnit A) (e f : κ ≃ ι) :
    p.value (A.submatrix e f) = p.value A := by
  let B := A.submatrix e e
  let τ := f.trans e.symm
  let R : Matrix κ κ ℂ := (1 : Matrix κ κ ℂ).submatrix id τ
  have hR : MonomialMatrix R := by
    refine ⟨τ,fun _ => 1,by simp,?_⟩
    intro i j
    rfl
  have hB : IsUnit B := (Matrix.isUnit_submatrix_equiv e e).mpr hA
  have hmul : B * R = A.submatrix e f := by
    change B * (1 : Matrix κ κ ℂ).submatrix (Equiv.refl κ) τ = _
    rw [Matrix.mul_submatrix_one]
    ext i j
    simp [B,τ,Matrix.submatrix_apply]
  have hm := p.monomial B 1 R hB MonomialMatrix.one hR
  rw [one_mul,hmul] at hm
  calc
    _ = p.value B := hm
    _ = p.value A := p.reindex e.symm A hA

end MatrixPrice

namespace MatrixPrice
variable (p : MatrixPrice)
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem corner (K : Matrix ι ι ℂ) (hK : IsUnit K) (rows cols : κ → ι)
    (hr : Function.Injective rows) (hc : Function.Injective cols)
    (hM : IsUnit (K.submatrix rows cols)) :
    p.value (K.submatrix rows cols) ≤ p.value K := by
  classical
  let δ := {i : ι // i ∉ Set.range rows}
  let ε := {i : ι // i ∉ Set.range cols}
  let er := extendInjection rows hr
  let ec₀ := extendInjection cols hc
  have hcard : Fintype.card δ = Fintype.card ε := by
    have h1 := Fintype.card_congr er
    have h2 := Fintype.card_congr ec₀
    simp only [Fintype.card_sum] at h1 h2
    change Fintype.card κ + Fintype.card δ = Fintype.card ι at h1
    change Fintype.card κ + Fintype.card ε = Fintype.card ι at h2
    omega
  let ec : κ ⊕ δ ≃ ι :=
    (Equiv.sumCongr (Equiv.refl κ) (Fintype.equivOfCardEq hcard)).trans ec₀
  let A := K.submatrix er ec
  have hAu : IsUnit A := (Matrix.isUnit_submatrix_equiv er ec).mpr hK
  have htop : A.toBlocks₁₁ = K.submatrix rows cols := by
    ext i j
    rfl
  have h := p.corner_block A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂
    (htop ▸ hM) (by rw [Matrix.fromBlocks_toBlocks]; exact hAu)
  rw [Matrix.fromBlocks_toBlocks,htop] at h
  exact h.trans_eq (p.submatrix_equiv K hK er ec)

theorem le_shear (G : Matrix ι ι ℂ) (hG : IsUnit G) :
    p.value G ≤ p.value (rectangularShear G) := by
  have h := p.corner (rectangularShear G) (rectangularShear_unit G)
    Sum.inl Sum.inr Sum.inl_injective Sum.inr_injective hG
  exact h

end MatrixPrice

namespace TypedDAG
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem price (C : TypedDAG ι ι) (p : MatrixPrice) (G : Matrix ι ι ℂ)
    (hG : IsUnit G) (hC : ∀ x, C.eval x = G.mulVec x) :
    p.value G ≤ 8*(C.size:ℝ)+2*Fintype.card ι :=
  (p.le_shear G hG).trans (C.shear_price p G hC)
end TypedDAG
end ExactFourier

end

section
/-! Charged common-generator circuits for the active coefficient boundary.
Generator outputs are shared across output times; every scalar weight is charged. -/
namespace ExactFourier
open scoped BigOperators
namespace TypedDAG
variable {α β γ ι : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype ι]

theorem size_weightedBlocks (W : Matrix α (β × γ) ℂ) (C : γ → TypedDAG ι ι) :
    (weightedBlocks W C).size = Fintype.card β * (∑ g, (C g).size) +
      2*Fintype.card ι*Fintype.card α*Fintype.card β*Fintype.card γ := by
  simp [weightedBlocks,Fintype.sum_prod_type]
  ring

theorem eval_weightedBlocks (W : Matrix α (β × γ) ℂ) (C : γ → TypedDAG ι ι)
    (G : γ → Matrix ι ι ℂ) (hC : ∀ g x, (C g).eval x = (G g).mulVec x) (x : β × ι → ℂ) :
    (weightedBlocks W C).eval x = (blockMatrix W G).mulVec x := by
  funext a
  simp only [weightedBlocks,eval_comp,eval_outputs,eval_inputs,eval_parallel,eval_matrix,
    eval_stack,hC,Function.comp_apply,Prod.swap,Matrix.mulVec,dotProduct,blockMatrix,
    Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.sum_comm]

theorem eval_addIdentity [DecidableEq ι] (C : TypedDAG ι ι) (A : Matrix ι ι ℂ)
    (hC : ∀ x, C.eval x=A.mulVec x) (x : ι → ℂ) :
    C.addIdentity.eval x=(1+A).mulVec x := by
  simp [addIdentity,hC,Matrix.add_mulVec,Pi.add_def]

end TypedDAG
end ExactFourier

end

section
/-! Uniform O((k+1)^2 n^k) DAGs for each tensor coefficient, with no
invertibility assumptions at interpolation nodes. -/
namespace ExactFourier
open TensorAxis PolynomialDAG PolynomialMatrix
namespace Boundary
variable {α : Type} [Fintype α] [DecidableEq α]

theorem exists_tensor_coefficient_dag (G : Matrix α α (Polynomial ℂ)) :
    ∃ B : ℕ, ∀ k j : ℕ, ∃ C : TypedDAG (Space α k) (Space α k),
      C.size ≤ B*(k+1)^2*Fintype.card α^k ∧
      ∀ x, C.eval x=(coefficientMatrix (power G k) j).mulVec x := by
  let d := PolynomialMatrix.bound G
  let B := 2*Fintype.card α*(d+1)+2*(d+1)^2
  refine ⟨B,?_⟩
  intro k j
  have hdeg := bounded_power G (le_bound G) k
  have heval (z : ℂ) : ∃ C : TypedDAG (Space α k) (Space α k),
      C.size ≤ 2*Fintype.card α*k*Fintype.card α^k ∧
      ∀ x, C.eval x=(evalMatrix (power G k) z).mulVec x := by
    refine ⟨TypedDAG.tensorPower (evalMatrix G z) k, (TypedDAG.size_tensorPower _ _).le,?_⟩
    intro x
    rw [TypedDAG.eval_tensorPower]
    congr 1
    exact (map_power (Polynomial.evalRingHom z) G k).symm
  obtain ⟨C,hC,hEval⟩ := exists_coefficients (power G k) (k*d+1) (j+1)
    (2*Fintype.card α*k*Fintype.card α^k) (fun a b => Nat.lt_succ_of_le (hdeg a b)) heval
  refine ⟨C.outputs (fun i => (⟨j,by omega⟩,i)),?_,?_⟩
  · rw [TypedDAG.size_outputs]
    apply hC.trans
    rw [card_space]
    have hm : k*d+1 ≤ (d+1)*(k+1) := by nlinarith
    calc
      _ ≤ ((d+1)*(k+1))*(2*Fintype.card α*(k+1)*Fintype.card α^k) +
          2*((d+1)*(k+1))*((d+1)*(k+1))*Fintype.card α^k := by gcongr ; omega
      _ = B*(k+1)^2*Fintype.card α^k := by dsimp [B]; ring
  · intro x
    funext u
    rw [TypedDAG.eval_outputs,hEval]
    rfl

end Boundary
end ExactFourier

end

section
/-! The exact disjoint active set and its direct-summand price. -/
namespace ExactFourier.Boundary
open scoped BigOperators

theorem card_times (t d e : ℕ) : Fintype.card (Times t d e) ≤ e+2*d := by
  let f : Times t d e → Fin (e+2*d) := fun a =>
    if h : a.val.val < t-d then ⟨a.val.val,by
      have ha := a.property
      unfold ActiveTime at ha
      omega⟩
    else ⟨e+d+(a.val.val-(t-d)),by have ha := a.val.isLt; omega⟩
  have hf : Function.Injective f := by
    intro a b hab
    have h := congrArg Fin.val hab
    simp only [f] at h
    split_ifs at h with ha hb hb <;> dsimp only at h
    · exact Subtype.ext (Fin.ext h)
    · have hb' := b.val.isLt
      have ha' := a.property
      unfold ActiveTime at ha'
      omega
    · have ha' := a.val.isLt
      have hb' := b.property
      unfold ActiveTime at hb'
      omega
    · apply Subtype.ext; apply Fin.ext
      omega
  simpa using Fintype.card_le_of_injective f hf

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem active_split (t d e : ℕ) (η ℓ : Polynomial ℂ) (hℓ : ℓ.Monic)
    (J G : Matrix ι ι (Polynomial ℂ)) (ht : ℓ.natDegree=t) (hd : 0<d)
    (hG : ∀ i j, (G i j).natDegree ≤ d) (hJ : ∀ i j, (J i j).natDegree ≤ e) :
    (1+activeCorrection t d η ℓ J G).submatrix (timeActiveSplit t d e) (timeActiveSplit t d e) =
      Matrix.fromBlocks (activeMatrix t d e η ℓ J G) 0 0 1 := by
  simp only [Matrix.submatrix_add,Pi.add_apply,Matrix.submatrix_one_equiv]
  ext a b
  rcases a with ⟨a,i⟩|⟨a,i⟩ <;> rcases b with ⟨b,j⟩|⟨b,j⟩
  · simp [timeActiveSplit,activeMatrix,Matrix.submatrix,Matrix.one_apply]
  · have hz := activeCorrection_column_support t d η ℓ hℓ J G ht hG (a.val,i) (b.val,j)
      (by change b.val.val < t-d; have hb := b.property; unfold ActiveTime at hb; omega)
    have hne : a.val ≠ b.val := by intro h; exact b.property (h ▸ a.property)
    simp [timeActiveSplit,Matrix.submatrix,hz]
  · have hz := activeCorrection_row_support t d e η ℓ hℓ J G ht hd hG hJ (a.val,i) (b.val,j) a.property
    have hne : a.val ≠ b.val := by intro h; exact a.property (h.symm ▸ b.property)
    simp [timeActiveSplit,Matrix.submatrix,hz]
  · have hz := activeCorrection_row_support t d e η ℓ hℓ J G ht hd hG hJ (a.val,i) (b.val,j) a.property
    simp [timeActiveSplit,Matrix.submatrix,Matrix.one_apply,hz]

theorem active_price (p : MatrixPrice) (t d e : ℕ) (η ℓ : Polynomial ℂ) (hℓ : ℓ.Monic)
    (J G : Matrix ι ι (Polynomial ℂ)) (ht : ℓ.natDegree=t) (hd : 0<d)
    (hG : ∀ i j, (G i j).natDegree ≤ d) (hJ : ∀ i j, (J i j).natDegree ≤ e)
    (hu : IsUnit (1+activeCorrection t d η ℓ J G)) :
    IsUnit (activeMatrix t d e η ℓ J G) ∧
      p.value (1+activeCorrection t d η ℓ J G) = p.value (activeMatrix t d e η ℓ J G) := by
  have he := active_split t d e η ℓ hℓ J G ht hd hG hJ
  have hh := (Matrix.isUnit_submatrix_equiv (timeActiveSplit t d e) (timeActiveSplit t d e)).mpr hu
  rw [he] at hh
  have ha := (Matrix.isUnit_fromBlocks_zero₂₁.mp hh).1
  refine ⟨ha,?_⟩
  rw [← p.submatrix_equiv _ hu (timeActiveSplit t d e) (timeActiveSplit t d e),he,p.identity_pad _ ha]

end ExactFourier.Boundary

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.BoundaryActiveCircuit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/-! Common ordered spatial generators for the active boundary DAG. Scalar
weights may be arbitrarily large and depend on the modulus; every use is charged. -/
namespace ExactFourier.Boundary
open scoped BigOperators
open TensorAxis PolynomialMatrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem activeMatrix_blocks (t d e : ℕ) (η ℓ : Polynomial ℂ) (hℓ : ℓ.Monic)
    (J G : Matrix ι ι (Polynomial ℂ))
    (hG : Bounded G d) (hJ : Bounded J e) :
    activeMatrix t d e η ℓ J G = 1 + TypedDAG.blockMatrix (activeWeights t d e η ℓ)
      (fun ij => coefficientMatrix J ij.1.val * coefficientMatrix G ij.2.val) := by
  unfold activeMatrix
  congr 1
  ext a b
  have h := ordered_span (if a.1.val.val<t-d then 1 else η) ℓ hℓ J G hG hJ a.1.val.val b.1.val.val
  have hh := congrFun (congrFun h a.2) b.2
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at hh
  simp only [Matrix.submatrix_apply,activeCorrection,TypedDAG.blockMatrix,activeWeights,Fintype.sum_prod_type]
  simp only [← Fin.sum_univ_eq_sum_range] at hh
  by_cases ha : a.1.val.val<t-d <;> simpa [ha,coefficientMatrix] using hh

theorem exists_active_dag (t d e sG sJ : ℕ) (η ℓ : Polynomial ℂ) (hℓ : ℓ.Monic)
    (J G : Matrix ι ι (Polynomial ℂ)) (hG : Bounded G d) (hJ : Bounded J e)
    (CG : (j : Fin (d+1)) → TypedDAG ι ι) (CJ : (i : Fin (e+1)) → TypedDAG ι ι)
    (hsG : ∀ j, (CG j).size ≤ sG) (hsJ : ∀ i, (CJ i).size ≤ sJ)
    (heG : ∀ j x, (CG j).eval x=(coefficientMatrix G j.val).mulVec x)
    (heJ : ∀ i x, (CJ i).eval x=(coefficientMatrix J i.val).mulVec x) :
    ∃ C : TypedDAG (Times t d e × ι) (Times t d e × ι),
      C.size ≤ Fintype.card (Times t d e)*((e+1)*(d+1))*(sG+sJ) +
        2*Fintype.card ι*Fintype.card (Times t d e)^2*((e+1)*(d+1)) +
        Fintype.card (Times t d e)*Fintype.card ι ∧
      ∀ x, C.eval x=(activeMatrix t d e η ℓ J G).mulVec x := by
  let Cij := fun ij : Fin (e+1) × Fin (d+1) => (CJ ij.1).comp (CG ij.2)
  refine ⟨(TypedDAG.weightedBlocks (activeWeights t d e η ℓ) Cij).addIdentity,?_,?_⟩
  · rw [TypedDAG.size_addIdentity,TypedDAG.size_weightedBlocks]
    have hs : (∑ ij, (Cij ij).size) ≤ ((e+1)*(d+1))*(sG+sJ) := by
      calc
        _ ≤ ∑ _ : Fin (e+1) × Fin (d+1), (sG+sJ) :=
          Finset.sum_le_sum (fun ij _ => Nat.add_le_add (hsG ij.2) (hsJ ij.1))
        _ = _ := by simp
    simp only [Fintype.card_prod,Fintype.card_fin]
    calc
      _ ≤ Fintype.card (Times t d e)*(((e+1)*(d+1))*(sG+sJ)) +
          2*Fintype.card ι*Fintype.card (Times t d e)*Fintype.card (Times t d e)*((e+1)*(d+1)) +
          Fintype.card (Times t d e)*Fintype.card ι := by gcongr
      _ = _ := by ring
  · intro x
    rw [activeMatrix_blocks t d e η ℓ hℓ J G hG hJ]
    apply TypedDAG.eval_addIdentity
    apply TypedDAG.eval_weightedBlocks
    intro ij v
    rw [TypedDAG.eval_comp,heG,heJ,Matrix.mulVec_mulVec]

end ExactFourier.Boundary

end

section
/-! Uniform sixth-degree active correction bound. No inverse evaluation circuit
and no bound on scalar interpolation weights is used. -/
namespace ExactFourier.Boundary
open TensorAxis PolynomialMatrix
variable {α : Type} [Fintype α] [DecidableEq α]

theorem exists_uniform_active_dag (G J : Matrix α α (Polynomial ℂ))
    (dg dj : ℕ) (hG : Bounded G dg) (hJ : Bounded J dj) :
    ∃ A : ℕ, ∀ k t : ℕ, ∀ η ℓ : Polynomial ℂ, ℓ.Monic →
      ∃ C : TypedDAG (Times t (k*dg) (k*dj) × Space α k) (Times t (k*dg) (k*dj) × Space α k),
        C.size ≤ A*(k+1)^6*Fintype.card α^k ∧
        ∀ x, C.eval x=(activeMatrix t (k*dg) (k*dj) η ℓ (power J k) (power G k)).mulVec x := by
  obtain ⟨BG,hBG⟩ := exists_tensor_coefficient_dag G
  obtain ⟨BJ,hBJ⟩ := exists_tensor_coefficient_dag J
  let a := dj+2*dg
  let b := (dj+1)*(dg+1)
  let A := a*b*(BG+BJ)+2*a^2*b+a
  refine ⟨A,?_⟩
  intro k t η ℓ hℓ
  choose CG hsG heG using fun j : Fin (k*dg+1) => hBG k j.val
  choose CJ hsJ heJ using fun i : Fin (k*dj+1) => hBJ k i.val
  obtain ⟨C,hC,heC⟩ := exists_active_dag t (k*dg) (k*dj)
    (BG*(k+1)^2*Fintype.card α^k) (BJ*(k+1)^2*Fintype.card α^k) η ℓ hℓ
    (power J k) (power G k) (bounded_power G hG k) (bounded_power J hJ k)
    CG CJ hsG hsJ heG heJ
  refine ⟨C,hC.trans ?_,heC⟩
  rw [card_space]
  have hr : Fintype.card (Times t (k*dg) (k*dj)) ≤ a*(k+1) := by
    apply (card_times _ _ _).trans
    dsimp [a]
    nlinarith
  have hg : (k*dj+1)*(k*dg+1) ≤ b*(k+1)^2 := by
    calc
      _ ≤ ((dj+1)*(k+1))*((dg+1)*(k+1)) := by gcongr <;> nlinarith
      _ = _ := by dsimp [b]; ring
  have h5 : (k+1)^5 ≤ (k+1)^6 := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : (k+1)^4 ≤ (k+1)^6 := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : k+1 ≤ (k+1)^6 := Nat.le_self_pow (by omega) _
  calc
    _ ≤ (a*(k+1))*(b*(k+1)^2)*(BG*(k+1)^2*Fintype.card α^k+BJ*(k+1)^2*Fintype.card α^k) +
      2*Fintype.card α^k*(a*(k+1))^2*(b*(k+1)^2) + a*(k+1)*Fintype.card α^k := by gcongr
    _ = a*b*(BG+BJ)*(k+1)^5*Fintype.card α^k +
      (2*a^2*b)*(k+1)^4*Fintype.card α^k + a*(k+1)*Fintype.card α^k := by ring
    _ ≤ a*b*(BG+BJ)*(k+1)^6*Fintype.card α^k +
      (2*a^2*b)*(k+1)^6*Fintype.card α^k + a*(k+1)^6*Fintype.card α^k := by gcongr
    _ = A*(k+1)^6*Fintype.card α^k := by dsimp [A]; ring

theorem exists_uniform_active_price (p : MatrixPrice) (G J : Matrix α α (Polynomial ℂ))
    (dg dj : ℕ) (hG : Bounded G dg) (hJ : Bounded J dj) :
    ∃ A : ℕ, ∀ k t : ℕ, ∀ η ℓ : Polynomial ℂ, ℓ.Monic → ℓ.natDegree=t → 0<k*dg →
      IsUnit (1+activeCorrection t (k*dg) η ℓ (power J k) (power G k)) →
      p.value (1+activeCorrection t (k*dg) η ℓ (power J k) (power G k)) ≤
        (A:ℝ)*(k+1:ℝ)^6*Fintype.card α^k := by
  obtain ⟨A,hA⟩ := exists_uniform_active_dag G J dg dj hG hJ
  refine ⟨8*A+2*(dj+2*dg),?_⟩
  intro k t η ℓ hℓ ht hd hu
  obtain ⟨C,hC,he⟩ := hA k t η ℓ hℓ
  obtain ⟨ha,hp⟩ := active_price p t (k*dg) (k*dj) η ℓ hℓ (power J k) (power G k) ht hd
    (bounded_power G hG k) (bounded_power J hJ k) hu
  rw [hp]
  have hc := C.price p _ ha he
  have hsz : (C.size:ℝ) ≤ (A:ℝ)*(k+1:ℝ)^6*Fintype.card α^k := by exact_mod_cast hC
  have hcard : Fintype.card (Times t (k*dg) (k*dj)) ≤ (dj+2*dg)*(k+1)^6 := by
    apply (card_times _ _ _).trans
    calc
      _ ≤ (dj+2*dg)*(k+1) := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)
  have hcr : (Fintype.card (Times t (k*dg) (k*dj)):ℝ) ≤ (dj+2*dg:ℝ)*(k+1:ℝ)^6 := by exact_mod_cast hcard
  rw [Fintype.card_prod,card_space] at hc
  push_cast at hc ⊢
  have hh := mul_le_mul_of_nonneg_right hcr (by positivity : (0:ℝ) ≤ (Fintype.card α:ℝ)^k)
  nlinarith only [hc,hsz,hh]

end ExactFourier.Boundary

end

section
/-! Uniform scalar-prefix price; the untouched suffix is restored literally. -/
namespace ExactFourier.ScalarConvolution
open CoefficientTime

theorem exists_prefix_dag (t T : ℕ) (ht : 0<t) (f : PowerSeries ℂ) :
    ∃ C : LinearDAG t t, C.size ≤ 52*t*(Nat.log 2 t+1) ∧
      ∀ x, C.eval x=(prefixScalar t T f).mulVec x := by
  obtain ⟨C,hC,he⟩ := exists_truncation_dag t ht f
  let I : LinearDAG t t := LinearDAG.wires Fin.castSucc
  refine ⟨(C.fanout I).withOutputs (fun i => if i.val<T then Fin.castAdd t i else Fin.natAdd t i),?_,?_⟩
  · exact hC
  · intro x
    funext i
    rw [LinearDAG.eval_withOutputs,LinearDAG.eval_fanout]
    simp only [Function.comp_apply]
    by_cases hi : i.val<T
    · simp only [hi,ite_true,Fin.addCases_left,he]
      simp [Matrix.mulVec,dotProduct,prefixScalar,hi]
    · simp only [hi,ite_false,Fin.addCases_right]
      have hm : (prefixScalar t T f).mulVec x i = x i := by
        simp [Matrix.mulVec,dotProduct,prefixScalar,hi,Matrix.one_apply]
      rw [hm]
      simp [I,LinearDAG.eval_wires]

theorem prefix_inv (t T : ℕ) (f : PowerSeries ℂ)
    (hf : PowerSeries.constantCoeff f ≠ 0) :
    (prefixScalar t T f)⁻¹=prefixScalar t T f⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [← prefixScalar_mul,PowerSeries.mul_inv_cancel _ hf,prefixScalar_one]

theorem price_prefix (p : MatrixPrice) (t T : ℕ) (ht : 0<t)
    (f : PowerSeries ℂ) (hf : PowerSeries.constantCoeff f ≠ 0) :
    p.value (prefixScalar t T f) ≤ (627/Real.log 2)*(t:ℝ)*Real.log (2*t) := by
  obtain ⟨C,hC,hCe⟩ := exists_prefix_dag t T ht f
  obtain ⟨D,hD,hDe⟩ := exists_prefix_dag t T ht f⁻¹
  have hU := prefixScalar_isUnit t T f (isUnit_iff_ne_zero.mpr hf)
  have hInv : ∀ x, D.eval x=(prefixScalar t T f)⁻¹.mulVec x := by
    intro x; rw [prefix_inv t T f hf]; exact hDe x
  have hb := p.twoWay_DAG_bound (prefixScalar t T f) hU C D hCe hInv
  have hc' : (C.size:ℝ) ≤ 52*(t:ℝ)*(Nat.log 2 t+1) := by exact_mod_cast hC
  have hd' : (D.size:ℝ) ≤ 52*(t:ℝ)*(Nat.log 2 t+1) := by exact_mod_cast hD
  have ht' : (0:ℝ)<t := by exact_mod_cast ht
  have hl' : (0:ℝ)≤Nat.log 2 t := Nat.cast_nonneg _
  have hn : p.value (prefixScalar t T f) ≤ 627*(t:ℝ)*(Nat.log 2 t+1) := by nlinarith
  have h2 : (0:ℝ)<Real.log 2 := Real.log_pos (by norm_num)
  have hp : (2:ℝ)^Nat.log 2 t ≤ t := by exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt ht)
  have hl : (Nat.log 2 t:ℝ)*Real.log 2 ≤ Real.log t := by
    simpa only [Real.log_pow] using Real.log_le_log (pow_pos (by norm_num : (0:ℝ)<2) _) hp
  have he : (Nat.log 2 t:ℝ)+1 ≤ Real.log (2*t)/Real.log 2 := by
    apply (le_div_iff₀ h2).mpr
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (ne_of_gt ht')]
    linarith
  calc
    _ ≤ 627*(t:ℝ)*(Nat.log 2 t+1) := hn
    _ ≤ 627*(t:ℝ)*(Real.log (2*t)/Real.log 2) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

end ExactFourier.ScalarConvolution

end

section
namespace ExactFourier.MatrixPrice
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem conjugate_le (p : MatrixPrice) (P A : Matrix ι ι ℂ)
    (hP : IsUnit P) (hA : IsUnit A) :
    p.value (P*A*P⁻¹) ≤ 2*p.value P+p.value A := by
  have hPi := Matrix.isUnit_nonsing_inv_iff.mpr hP
  have h1 := p.mul_le P A hP hA
  have h2 := p.mul_le (P*A) P⁻¹ (hP.mul hA) hPi
  rw [p.inverse P hP] at h2
  linarith

theorem le_conjugate (p : MatrixPrice) (P A : Matrix ι ι ℂ)
    (hP : IsUnit P) (hA : IsUnit A) :
    p.value A ≤ 2*p.value P+p.value (P*A*P⁻¹) := by
  have hPi := Matrix.isUnit_nonsing_inv_iff.mpr hP
  have h := p.conjugate_le P⁻¹ (P*A*P⁻¹) hPi ((hP.mul hA).mul hPi)
  have hh : P⁻¹*(P*A*P⁻¹)*(P⁻¹)⁻¹=A := by
    rw [Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP)]
    calc
      _ = (P⁻¹*P)*A*(P⁻¹*P) := by noncomm_ring
      _ = A := by rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hP)]; simp
  rw [hh,p.inverse P hP] at h
  exact h

theorem scalar (p : MatrixPrice) (A : Matrix ι ι ℂ) (hA : IsUnit A)
    (c : ℂ) (hc : c≠0) : p.value (c • A)=p.value A := by
  have he : c • A = Matrix.diagonal (fun _ : ι => c)*A*1 := by
    ext i j
    simp [Matrix.diagonal_mul,Matrix.smul_apply]
  rw [he]
  exact p.monomial A _ _ hA (MonomialMatrix.diagonal _ (fun _ => hc)) MonomialMatrix.one

theorem scalar_unit (A : Matrix ι ι ℂ) (hA : IsUnit A)
    (c : ℂ) (hc : c≠0) : IsUnit (c • A) := by
  have he : c • A = Matrix.diagonal (fun _ : ι => c)*A := by
    ext i j
    simp [Matrix.diagonal_mul,Matrix.smul_apply]
  rw [he]
  exact (Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr (fun _ => isUnit_iff_ne_zero.mpr hc))).mul hA

theorem prefix_tensor_price (p : MatrixPrice) (t T : ℕ) (ht : 0<t)
    (f : PowerSeries ℂ) (hf : PowerSeries.constantCoeff f ≠ 0) :
    p.value (CoefficientTime.prefixScalar t T f ⊗ₖ (1 : Matrix ι ι ℂ)) ≤
      (Fintype.card ι:ℝ)*(627/Real.log 2)*(t:ℝ)*Real.log (2*t) := by
  rw [p.tensor _ _ (CoefficientTime.prefixScalar_isUnit _ _ _ (isUnit_iff_ne_zero.mpr hf)) isUnit_one,p.one,mul_zero,add_zero]
  have h := ScalarConvolution.price_prefix p t T ht f hf
  calc
    _ ≤ (Fintype.card ι:ℝ)*((627/Real.log 2)*(t:ℝ)*Real.log (2*t)) := by gcongr
    _ = _ := by ring

end ExactFourier.MatrixPrice

end

section
/-! Uniform coefficient-boundary comparison, 06-feedback:20--46. All modulus
coefficients are literal charged constants. The estimate even holds at short
lengths; its intended use is t>k*deg G. -/
namespace ExactFourier.Boundary
open PolynomialMatrix TensorAxis CoefficientTime
open scoped Kronecker
variable {α : Type} [Fintype α] [DecidableEq α]

theorem exists_boundary_bound (p : MatrixPrice) (G : Matrix α α (Polynomial ℂ))
    (hG0 : IsUnit (G.map (fun f => f.coeff 0))) :
    ∃ C : ℝ, 0≤C ∧ ∀ k t : ℕ, 0<k → 0<t → ∀ ℓ : Polynomial ℂ,
      ℓ.Monic → ℓ.natDegree=t → ℓ.coeff 0≠0 →
      IsUnit (modulusMatrix t ℓ (power G k)) →
      |p.value (modulusMatrix t ℓ (power G k))-p.value (timeMatrix t (power G k))| ≤
        C*(Fintype.card α:ℝ)^k*((t:ℝ)*Real.log (2*t)+(k+1:ℝ)^6) := by
  let J := G.adjugate
  let u := G.det
  let dg := bound G+1
  let dj := bound J
  have hG : Bounded G dg := fun i j => (le_bound G i j).trans (Nat.le_succ _)
  have hJ : Bounded J dj := le_bound J
  obtain ⟨A,hA⟩ := exists_uniform_active_price p G J dg dj hG hJ
  let C : ℝ := 1254/Real.log 2+A
  have hl2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro k t hk ht ℓ hℓ hlt hℓ0 hW
  have hE : (fun f : Polynomial ℂ => f.coeff 0) = Polynomial.evalRingHom 0 := by
    funext f
    exact Polynomial.coeff_zero_eq_eval_zero f
  have hu : u.coeff 0≠0 := by
    have hd := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hG0)
    have he : (G.map (fun f => f.coeff 0)).det=u.coeff 0 := by
      rw [hE,congrFun hE u]
      exact (RingHom.map_det (Polynomial.evalRingHom 0) G).symm
    rwa [he] at hd
  have huk : (u^k).coeff 0≠0 := by
    simpa only [Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_pow] using pow_ne_zero k (by simpa only [Polynomial.coeff_zero_eq_eval_zero] using hu)
  have hGJ : power G k * power J k=Matrix.scalar (Space α k) (u^k) := by
    rw [mul_power]
    have h : G*J=u•1 := Matrix.mul_adjugate G
    rw [h,Cascade.power_smul,power_one]
    ext i j
    simp [Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.one_apply,Matrix.smul_apply]
  have hGk0 : IsUnit ((power G k).map (fun f => f.coeff 0)) := by
    have he : (power G k).map (fun f => f.coeff 0)=power (G.map (fun f => f.coeff 0)) k := by
      rw [hE]
      exact map_power (Polynomial.evalRingHom 0) G k
    rw [he]
    exact unit_power _ hG0 k
  let f : PowerSeries ℂ := ((u^k : Polynomial ℂ):PowerSeries ℂ)*(ℓ:PowerSeries ℂ)⁻¹
  let P := prefixScalar t (t-k*dg) f ⊗ₖ (1 : Matrix (Space α k) (Space α k) ℂ)
  have hf : PowerSeries.constantCoeff f ≠ 0 := by
    simp only [f,map_mul,PowerSeries.constantCoeff_inv,Polynomial.constantCoeff_coe]
    exact mul_ne_zero huk (inv_ne_zero hℓ0)
  have hP : IsUnit P := TensorTools.unit_tensor _ _
    (prefixScalar_isUnit _ _ _ (isUnit_iff_ne_zero.mpr hf)) isUnit_one
  have hT : IsUnit (timeMatrix t (power G k)) := by
    rw [timeMatrix_eq_trunc]
    exact blockTrunc_isUnit _ _ hGk0
  have hR := (Matrix.isUnit_nonsing_inv_iff.mpr hT).mul hW
  let η := PowerSeries.trunc t ((ℓ:PowerSeries ℂ)*((u^k:Polynomial ℂ):PowerSeries ℂ)⁻¹)
  have he := prefix_conjugated_relative_map t (k*dg) (u^k) ℓ (power G k) (power J k)
    huk hℓ0 hGJ hGk0 hℓ hlt (bounded_power G hG k)
  change P*((timeMatrix t (power G k))⁻¹*modulusMatrix t ℓ (power G k))*P⁻¹ =
    1+activeCorrection t (k*dg) η ℓ (power J k) (power G k) at he
  have hactive : IsUnit (1+activeCorrection t (k*dg) η ℓ (power J k) (power G k)) := by
    rw [← he]
    exact (hP.mul hR).mul (Matrix.isUnit_nonsing_inv_iff.mpr hP)
  have hb := hA k t η ℓ hℓ hlt (Nat.mul_pos hk (by dsimp [dg]; omega)) hactive
  have hp := p.prefix_tensor_price (ι := Space α k) t (t-k*dg) ht f hf
  change p.value P ≤ _ at hp
  rw [card_space] at hp
  push_cast at hp
  have hconj := p.le_conjugate P _ hP hR
  rw [he] at hconj
  have hdif := p.difference_le _ _ hT hW
  have hlog : 0≤(t:ℝ)*Real.log (2*t) := by
    have htr : (1:ℝ)≤t := by exact_mod_cast ht
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  have hC1 : 1254/Real.log 2≤C := by dsimp [C]; linarith [Nat.cast_nonneg (α := ℝ) A]
  have hC2 : (A:ℝ)≤C := by
    have hpos : (0:ℝ)≤1254/Real.log 2 := by positivity
    dsimp [C]; linarith
  calc
    _ ≤ 2*p.value P+p.value (1+activeCorrection t (k*dg) η ℓ (power J k) (power G k)) := hdif.trans hconj
    _ ≤ 2*((Fintype.card α:ℝ)^k*(627/Real.log 2)*(t:ℝ)*Real.log (2*t))+
        (A:ℝ)*(k+1:ℝ)^6*(Fintype.card α:ℝ)^k := add_le_add (by linarith [hp]) hb
    _ = (1254/Real.log 2)*(Fintype.card α:ℝ)^k*((t:ℝ)*Real.log (2*t))+
        (A:ℝ)*(Fintype.card α:ℝ)^k*(k+1:ℝ)^6 := by ring
    _ ≤ C*(Fintype.card α:ℝ)^k*((t:ℝ)*Real.log (2*t))+
        C*(Fintype.card α:ℝ)^k*(k+1:ℝ)^6 := by gcongr
    _ = _ := by ring

end ExactFourier.Boundary

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.PolynomialClearing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier
open TensorAxis CoefficientTime
open scoped Kronecker
namespace Boundary
variable {α : Type} [Fintype α] [DecidableEq α]

theorem time_power_clearing (G : Matrix α α (Polynomial ℂ))
    (H : Matrix α α (PowerSeries ℂ)) (q : Polynomial ℂ)
    (h : seriesMatrix G=(q:PowerSeries ℂ)•H) (k t : ℕ) :
    timeMatrix t (power G k) =
      (truncMatrix t ((q:PowerSeries ℂ)^k) ⊗ₖ (1 : Matrix (Space α k) (Space α k) ℂ))*
        blockTruncHom t (power H k) := by
  rw [timeMatrix_eq_trunc]
  have hh : seriesMatrix (power G k)=power (seriesMatrix G) k := by
    simpa only [seriesMatrix,RingHom.mapMatrix_apply] using
      map_power (Polynomial.coeToPowerSeries.ringHom : Polynomial ℂ →+* PowerSeries ℂ) G k
  rw [hh,h,Cascade.power_smul,← blockTrunc_smul_one,← map_mul,Matrix.smul_mul,one_mul]

theorem time_power_clearing_price (p : MatrixPrice) (G : Matrix α α (Polynomial ℂ))
    (H : Matrix α α (PowerSeries ℂ)) (q : Polynomial ℂ)
    (h : seriesMatrix G=(q:PowerSeries ℂ)•H)
    (hq : q.coeff 0≠0) (hH : IsUnit (H.map PowerSeries.constantCoeff)) (k t : ℕ) (ht : 0<t) :
    p.value (timeMatrix t (power G k)) ≤ p.value (blockTruncHom t (power H k))+
      (Fintype.card α:ℝ)^k*(627/Real.log 2)*(t:ℝ)*Real.log (2*t) := by
  have hq' : PowerSeries.constantCoeff ((q:PowerSeries ℂ)^k)≠0 := by simpa using pow_ne_zero k hq
  have h1 : IsUnit (truncMatrix t ((q:PowerSeries ℂ)^k)) := trunc_isUnit t _ (isUnit_iff_ne_zero.mpr hq')
  have h2 : IsUnit (blockTruncHom t (power H k)) := by
    apply blockTrunc_isUnit
    rw [map_power]
    exact unit_power _ hH k
  rw [time_power_clearing G H q h k t]
  have hm := p.mul_le _ _ (TensorTools.unit_tensor _ _ h1 isUnit_one) h2
  rw [p.tensor _ _ h1 isUnit_one,p.one,mul_zero,add_zero,card_space] at hm
  push_cast at hm
  have hp := ScalarConvolution.price_truncation p t ht ((q:PowerSeries ℂ)^k) hq'
  have hp' := mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ)≤(Fintype.card α:ℝ)^k)
  nlinarith

end Boundary
end ExactFourier

end

section
/-! Exact finite Taylor change of coefficient basis. -/
namespace ExactFourier.Taylor
open Polynomial
open scoped BigOperators Kronecker

theorem coefficient_sum (t : ℕ) (s : ℂ) (f : Polynomial ℂ) (hf : f.natDegree<t) (i : Fin t) :
    (taylor s f).coeff i.val = ∑ j : Fin t, (matrix t s) i j * f.coeff j.val := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow' hf]
  simp only [map_sum,taylor_mul,taylor_C,finsetSum_coeff,coeff_C_mul]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  simp only [matrix,mul_comm]

theorem matrix_mul (t : ℕ) (s r : ℂ) : matrix t s * matrix t r = matrix t (s+r) := by
  ext i j
  have hd : (taylor r (X^j.val : Polynomial ℂ)).natDegree<t := by
    rw [natDegree_taylor,natDegree_X_pow]
    exact j.isLt
  have h := coefficient_sum t s (taylor r (X^j.val : Polynomial ℂ)) hd i
  rw [taylor_taylor] at h
  simpa only [Matrix.mul_apply,matrix] using h.symm

theorem matrix_unit (t : ℕ) (s : ℂ) : IsUnit (matrix t s) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply Matrix.isUnit_det_of_right_inverse (B := matrix t (-s))
  rw [matrix_mul,add_neg_cancel,matrix_zero]

theorem taylor_modulus (t : ℕ) (s : ℂ) :
    taylor s ((X-C s)^t : Polynomial ℂ)=X^t := by simp

theorem remainder_coeff (t : ℕ) (s : ℂ) (f : Polynomial ℂ) (i : Fin t) :
    (taylor s (f %ₘ (X-C s)^t)).coeff i.val=(taylor s f).coeff i.val := by
  rw [modByMonic_eq_sub_mul_div,map_sub,taylor_mul,taylor_modulus,coeff_sub]
  rw [coeff_X_pow_mul']
  simp [Nat.not_le_of_lt i.isLt]

variable {α : Type} [Fintype α] [DecidableEq α]

theorem intertwine (t : ℕ) (ht : 0<t) (s : ℂ) (G : Matrix α α (Polynomial ℂ)) :
    (matrix t s ⊗ₖ (1 : Matrix α α ℂ))*Boundary.modulusMatrix t ((X-C s)^t) G =
      Boundary.timeMatrix t (translate s G)*(matrix t s ⊗ₖ (1 : Matrix α α ℂ)) := by
  ext ⟨ai,aj⟩ ⟨bi,bj⟩
  let a : Fin t × α := (ai,aj)
  let b : Fin t × α := (bi,bj)
  change _ = _
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.one_apply]
  have hL : (∑ j : Fin t, ∑ i : α, (matrix t s a.1 j * if a.2=i then 1 else 0)*
      Boundary.modulusMatrix t ((X-C s)^t) G (j,i) b) =
      (taylor s ((G a.2 b.2*X^b.1.val)%ₘ (X-C s)^t)).coeff a.1.val := by
    simp only [mul_ite,mul_one,mul_zero,ite_mul,zero_mul]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    have hdeg : ((X-C s)^t : Polynomial ℂ).natDegree=t := by simp
    have hne : ((X-C s)^t : Polynomial ℂ)≠1 := by
      intro he
      have hh := congrArg Polynomial.natDegree he
      rw [hdeg] at hh
      simp only [natDegree_one] at hh
      omega
    have hd := natDegree_modByMonic_lt (G a.2 b.2*X^b.1.val) ((monic_X_sub_C s).pow t) hne
    rw [hdeg] at hd
    exact (coefficient_sum t s _ hd a.1).symm
  rw [hL,remainder_coeff]
  simp only [mul_ite,mul_one,mul_zero,mul_ite,mul_zero]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [taylor_mul]
  have hh := CoefficientTime.coeff_mul_truncated
    ((taylor s (G a.2 b.2):Polynomial ℂ):PowerSeries ℂ)
    ((taylor s (X^b.1.val):Polynomial ℂ):PowerSeries ℂ) a.1
  rw [← Polynomial.coe_mul] at hh
  simpa only [Polynomial.coeff_coe,Boundary.timeMatrix,translate,Matrix.map_apply,
    coeff_mul_X_pow',matrix] using hh

end ExactFourier.Taylor

end

section
namespace ExactFourier.Taylor
open Polynomial CoefficientTime
open scoped Kronecker

theorem diagonal_factorization (t : ℕ) (s : ℂ) :
    matrix t s = Matrix.diagonal (fun i : Fin t => (i.val.factorial:ℂ)⁻¹) *
      (truncMatrix t (kernel s)).transpose * Matrix.diagonal (fun j : Fin t => (j.val.factorial:ℂ)) := by
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp only [matrix,taylor_X_pow,coeff_X_add_C_pow,Matrix.transpose_apply,truncMatrix,kernel,PowerSeries.coeff_mk]
  by_cases hij : i.val≤j.val
  · rw [ite_eq_left hij]
    have hfac : (j.val.choose i.val:ℂ)*(i.val.factorial:ℂ)*((j.val-i.val).factorial:ℂ)=(j.val.factorial:ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hij
    have hi : (i.val.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero i.val
    have hd : ((j.val-i.val).factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero (j.val-i.val)
    field_simp
    linear_combination s^(j.val-i.val)*hfac
  · rw [ite_eq_right hij,Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem price (p : MatrixPrice) (t : ℕ) (ht : 0<t) (s : ℂ) :
    p.value (matrix t s) ≤ (627/Real.log 2)*(t:ℝ)*Real.log (2*t) := by
  have hu : IsUnit (truncMatrix t (kernel s)) := trunc_isUnit t _ (by simp)
  rw [diagonal_factorization,p.monomial _ _ _ ((Matrix.isUnit_transpose _).mpr hu)
    (MonomialMatrix.diagonal _ (fun i => inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero i.val)))
    (MonomialMatrix.diagonal _ (fun i => by exact_mod_cast Nat.factorial_ne_zero i.val)),p.transpose _ hu]
  exact ScalarConvolution.price_truncation p t ht _ (by simp)

variable {α : Type} [Fintype α] [DecidableEq α]

theorem conjugacy (t : ℕ) (ht : 0<t) (s : ℂ) (G : Matrix α α (Polynomial ℂ)) :
    let P := matrix t s ⊗ₖ (1 : Matrix α α ℂ)
    P*Boundary.modulusMatrix t ((X-C s)^t) G*P⁻¹=Boundary.timeMatrix t (translate s G) := by
  let P := matrix t s ⊗ₖ (1 : Matrix α α ℂ)
  have hP : IsUnit P := TensorTools.unit_tensor _ _ (matrix_unit t s) isUnit_one
  change P*_*P⁻¹=_
  rw [intertwine t ht s G,Matrix.mul_assoc,
    Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det _).mp hP),mul_one]

theorem modulus_unit (t : ℕ) (ht : 0<t) (s : ℂ) (G : Matrix α α (Polynomial ℂ))
    (hG : IsUnit (G.map (Polynomial.eval s))) :
    IsUnit (Boundary.modulusMatrix t ((X-C s)^t) G) := by
  have hT : IsUnit (Boundary.timeMatrix t (translate s G)) := by
    rw [Boundary.timeMatrix_eq_trunc]
    apply blockTrunc_isUnit
    have he0 : (Boundary.seriesMatrix (translate s G)).map PowerSeries.constantCoeff = G.map (Polynomial.eval s) := by
      ext i j; simp [translate]
    rw [he0]
    exact hG
  have he := conjugacy t ht s G
  let P := matrix t s ⊗ₖ (1 : Matrix α α ℂ)
  have hP : IsUnit P := TensorTools.unit_tensor _ _ (matrix_unit t s) isUnit_one
  change P*_*P⁻¹=_ at he
  rw [← he] at hT
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hT
  rw [Matrix.det_mul,Matrix.det_mul] at hd
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (isUnit_iff_ne_zero.mp hd)).1).2

theorem modulus_lower (p : MatrixPrice) (t : ℕ) (ht : 0<t) (s : ℂ)
    (G : Matrix α α (Polynomial ℂ)) (hG : IsUnit (G.map (Polynomial.eval s))) :
    (t:ℝ)*p.value (G.map (Polynomial.eval s)) ≤
      p.value (Boundary.modulusMatrix t ((X-C s)^t) G) +
        2*(Fintype.card α:ℝ)*(627/Real.log 2)*(t:ℝ)*Real.log (2*t) := by
  let P := matrix t s ⊗ₖ (1 : Matrix α α ℂ)
  have hP : IsUnit P := TensorTools.unit_tensor _ _ (matrix_unit t s) isUnit_one
  have hW := modulus_unit t ht s G hG
  have hconj := p.conjugate_le P _ hP hW
  rw [conjugacy t ht s G] at hconj
  have he0 : (Boundary.seriesMatrix (translate s G)).map PowerSeries.constantCoeff =
      G.map (Polynomial.eval s) := by ext i j; simp [translate]
  have hlow := p.trunc_lower_bound t (Boundary.seriesMatrix (translate s G)) (by rw [he0]; exact hG)
  rw [he0,← Boundary.timeMatrix_eq_trunc] at hlow
  have hp := price p t ht s
  have hPt : p.value P=(Fintype.card α:ℝ)*p.value (matrix t s) := by
    rw [p.tensor _ _ (matrix_unit t s) isUnit_one,p.one,mul_zero,add_zero]
  rw [hPt] at hconj
  have hp' := mul_le_mul_of_nonneg_left hp (show (0:ℝ)≤Fintype.card α by positivity)
  nlinarith

end ExactFourier.Taylor

end

section
namespace ExactFourier.CellPoly
open Polynomial
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

@[simp] theorem eval_Z
    {β : Type} [Fintype β] [DecidableEq β] (D : Matrix β β ℂ) (s : ℂ) :
    (Z D).map (evalRingHom s)=1-s•D := by
  rw [Z,Matrix.map_sub _ (map_sub (evalRingHom s)),map_smul,
    Matrix.map_one _ (map_zero (evalRingHom s)) (map_one (evalRingHom s))]
  simp only [coe_evalRingHom,eval_X]
  congr 2
  ext i j
  exact eval_C

@[simp] theorem eval_a (D : Matrix β β ℂ) (s : ℂ) : (a D).eval s=(1-s•D).det := by
  change evalRingHom s ((Z D).det)=_
  rw [RingHom.map_det,RingHom.mapMatrix_apply,eval_Z]

@[simp] theorem eval_R (D : Matrix β β ℂ) (s : ℂ) :
    (R D).map (evalRingHom s)=(1-s•D).adjugate := by
  change (evalRingHom s).mapMatrix (Z D).adjugate=_
  rw [RingHom.map_adjugate,RingHom.mapMatrix_apply,eval_Z]

theorem adjugate_eq_det_smul_inv (A : Matrix β β ℂ) (hA : IsUnit A) :
    A.adjugate=A.det•A⁻¹ := by
  have h := congrArg (fun Q : Matrix β β ℂ => Q*A⁻¹) (Matrix.adjugate_mul A)
  rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA),mul_one,
    Matrix.smul_mul,one_mul] at h
  exact h

theorem eval_F
    {α : Type} {β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (M : Matrix α α ℂ) (C : Matrix α β ℂ)
    (B : Matrix β α ℂ) (D : Matrix β β ℂ) (s : ℂ)
    (hD : IsUnit (1-s•D)) :
    (F M C B D).map (evalRingHom s)=(a D).eval s • feedback M C B D s := by
  rw [F,Matrix.map_add _ (map_add (evalRingHom s)),map_smul,map_smul,
    Matrix.map_mul,Matrix.map_mul,eval_R]
  have hconst {ι κ : Type} (X : Matrix ι κ ℂ) : (X.map Polynomial.C).map (evalRingHom s)=X := by ext i j; simp
  rw [hconst,hconst,hconst,adjugate_eq_det_smul_inv _ hD]
  simp only [coe_evalRingHom,eval_X,eval_a,feedback,smul_add,Matrix.mul_smul,Matrix.smul_mul]
  congr 1
  exact smul_comm _ _ _

end ExactFourier.CellPoly

end

section
/-! The real limit used by the boundary comparison argument. Only the fixed real
prices are compared; no continuity of a price functional is used. -/
namespace ExactFourier
open Filter Topology

theorem boundaryError_tendsto : Tendsto boundaryError atTop (𝓝 0) := by
  have h1 : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun m : ℕ => (m:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have hi1 : Tendsto (fun m : ℕ => 1/((m:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h1
  have hi2 : Tendsto (fun m : ℕ => 1/((m:ℝ)+2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h2
  have hl : Tendsto (fun m : ℕ => Real.log ((m:ℝ)+2)/((m:ℝ)+2)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp h2
  have ha := (hi1.const_mul (Real.log 2)).add
    ((hl.mul ((tendsto_const_nhds (x := (1:ℝ))).add hi1)).const_mul 8)
  have hb := ha.add ((hi2.pow 2).mul hi1)
  simp only [mul_zero,zero_mul,add_zero] at hb
  convert hb using 1
  funext m
  have hn1 : (m:ℝ)+1 ≠ 0 := by positivity
  have hn2 : (m:ℝ)+2 ≠ 0 := by positivity
  dsimp [boundaryError]
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (pow_ne_zero _ hn2),Real.log_pow]
  field_simp
  ring

theorem fixed_price_of_boundary (x y C : ℝ)
    (h : ∀ k t : ℕ, 0 < k → 0 < t →
      (t:ℝ)*k*(x-y) ≤ C*((t:ℝ)*Real.log (2*t)+(k+1:ℝ)^6)) : x ≤ y := by
  have he (m : ℕ) : x-y ≤ C*boundaryError m := by
    have hh := h (m+1) ((m+2)^8) (by omega) (by positivity)
    push_cast at hh
    have ht : 0 < ((m:ℝ)+2)^8*((m:ℝ)+1) := by positivity
    have hh' : x-y ≤ (C*(((m:ℝ)+2)^8*Real.log (2*((m:ℝ)+2)^8)+((m:ℝ)+2)^6)) / (((m:ℝ)+2)^8*((m:ℝ)+1)) :=
      (le_div_iff₀ ht).mpr (by nlinarith only [hh])
    convert hh' using 1 ; dsimp [boundaryError] ; field_simp
  have hh := ge_of_tendsto (boundaryError_tendsto.const_mul C) (Filter.Eventually.of_forall he)
  have : x-y ≤ 0 := by simpa using hh
  linarith

end ExactFourier

end

section
/-! The literal feedback law; the state block D is not assumed invertible.
The limiting inequalities compare fixed matrix prices, never their continuity. -/
namespace ExactFourier.MatrixPrice
open TensorAxis CoefficientTime Polynomial
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem feedback (p : MatrixPrice) (M : Matrix α α ℂ) (C : Matrix α β ℂ)
    (B : Matrix β α ℂ) (D : Matrix β β ℂ) (s : ℂ)
    (hM : IsUnit M) (hK : IsUnit (Matrix.fromBlocks M C B D))
    (hD : IsUnit (1-s•D)) (hH : IsUnit (CellPoly.feedback M C B D s)) :
    p.value (CellPoly.feedback M C B D s) ≤ p.value (Matrix.fromBlocks M C B D) := by
  by_cases hs : s=0
  · subst s
    simpa [CellPoly.feedback] using p.corner_block M C B D hM hK
  by_cases hn : Fintype.card α=0
  · have : IsEmpty α := Fintype.card_eq_zero_iff.mp hn
    have he : CellPoly.feedback M C B D s=1 := by ext i; exact isEmptyElim i
    rw [he,p.one]
    exact p.nonneg _ hK
  let G := CellPoly.F M C B D
  let q := CellPoly.a D
  let H := CellSeries.transfer M C B D
  have hG0 : IsUnit (G.map (fun f => f.coeff 0)) := by
    have hE : (fun f : Polynomial ℂ => f.coeff 0)=evalRingHom 0 := by funext f; exact coeff_zero_eq_eval_zero f
    rw [hE]
    simpa only [G,CellPoly.eval_F_zero] using hM
  have hq0 : q.coeff 0≠0 := by simp [q,coeff_zero_eq_eval_zero]
  have hqs : q.eval s≠0 := by
    simpa only [q,CellPoly.eval_a] using isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hD)
  have hGs : G.map (eval s)=q.eval s • CellPoly.feedback M C B D s := by
    rw [← coe_evalRingHom]
    exact CellPoly.eval_F M C B D s hD
  have hGu : IsUnit (G.map (eval s)) := by
    rw [hGs]
    exact scalar_unit _ hH _ hqs
  have hpGs : p.value (G.map (eval s))=p.value (CellPoly.feedback M C B D s) := by
    rw [hGs,p.scalar _ hH _ hqs]
  have hH0 : IsUnit (H.map PowerSeries.constantCoeff) := by
    simpa only [H,CellSeries.constant_transfer] using hM
  have hclear : Boundary.seriesMatrix G=(q:PowerSeries ℂ)•H := (CellPoly.cleared_transfer M C B D).symm
  obtain ⟨CB,hCB,hboundary⟩ := Boundary.exists_boundary_bound p G hG0
  obtain ⟨CK,hCK,hcascade⟩ := Cascade.uniform_bound p M C B D hM hK
  let CS : ℝ := 627/Real.log 2
  have hCS : 0≤CS := by dsimp [CS]; positivity
  let E : ℝ := CB+CK+3*CS
  apply fixed_price_of_boundary (p.value (CellPoly.feedback M C B D s))
    (p.value (Matrix.fromBlocks M C B D)) (E*Fintype.card α)
  intro k t hk ht
  let ℓ : Polynomial ℂ := (X-Polynomial.C s)^t
  have hℓ : ℓ.Monic := (monic_X_sub_C s).pow t
  have hℓt : ℓ.natDegree=t := by simp [ℓ]
  have hℓ0 : ℓ.coeff 0≠0 := by
    simp [ℓ,coeff_zero_eq_eval_zero,hs]
  have hmap : (power G k).map (eval s)=power (G.map (eval s)) k := by
    rw [← coe_evalRingHom]
    exact map_power (evalRingHom s) G k
  have hGpu : IsUnit ((power G k).map (eval s)) := by rw [hmap]; exact unit_power _ hGu k
  have hW := Taylor.modulus_unit t ht s (power G k) hGpu
  have hlow := Taylor.modulus_lower p t ht s (power G k) hGpu
  rw [hmap,price_power p _ hGu,hpGs,card_space] at hlow
  push_cast at hlow
  have hb := hboundary k t hk ht ℓ hℓ hℓt hℓ0 hW
  have hb' := (abs_le.mp hb).2
  have hc := Boundary.time_power_clearing_price p G H q hclear hq0 hH0 k t ht
  have hcas := hcascade k t ht
  have hN : 0<(Fintype.card α:ℝ)^k := pow_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) k
  have hkn : (k+1:ℝ)^3≤(k+1:ℝ)^6 := pow_le_pow_right₀ (by have := Nat.cast_nonneg k (α := ℝ); linarith : (1:ℝ)≤k+1) (by omega)
  have hlog : 0≤(t:ℝ)*Real.log (2*t) := by
    have htr : (1:ℝ)≤t := by exact_mod_cast ht
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  have hrel : (Fintype.card (Fibers α k):ℝ)*Fintype.card α=(k:ℝ)*(Fintype.card α:ℝ)^k := by
    have hh := Triangular.calls_card_relation (β := α) k
    change Fintype.card (Fibers α k)*Fintype.card α=k*Fintype.card (Space α k) at hh
    rw [card_space] at hh
    exact_mod_cast hh
  have herror : (t:ℝ)*Fintype.card (Fibers α k)*
      (p.value (CellPoly.feedback M C B D s)-p.value (Matrix.fromBlocks M C B D)) ≤
      E*(Fintype.card α:ℝ)^k*((t:ℝ)*Real.log (2*t)+(k+1:ℝ)^6) := by
    have hpown := mul_le_mul_of_nonneg_left hkn (mul_nonneg hCK hN.le)
    have hextra : 0≤3*CS*(Fintype.card α:ℝ)^k*(k+1:ℝ)^6 := by positivity
    dsimp only [H] at hc
    dsimp only [ℓ] at hb'
    dsimp only [E,CS] at hpown hextra ⊢
    nlinarith only [hlow,hb',hc,hcas,hpown,hextra]
  have hm := mul_le_mul_of_nonneg_right herror (Nat.cast_nonneg (Fintype.card α) : (0:ℝ)≤_)
  apply (mul_le_mul_iff_right₀ hN).mp
  have ha := congrArg (fun a : ℝ => (t:ℝ)*a*
    (p.value (CellPoly.feedback M C B D s)-p.value (Matrix.fromBlocks M C B D))) hrel
  nlinarith only [hm,ha]

end ExactFourier.MatrixPrice

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.PivotAlgebra
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier.Pivot
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem factor (A : Matrix α α ℂ) (C : Matrix α β ℂ)
    (B : Matrix β α ℂ) (D : Matrix β β ℂ) :
    matrix A C B D=Matrix.fromBlocks A C 0 (1 : Matrix β β ℂ)*
      Matrix.fromBlocks (1 : Matrix α α ℂ) 0 (-D⁻¹*B) D⁻¹ := by
  simp [matrix,Matrix.fromBlocks_multiply,Matrix.mul_assoc,sub_eq_add_neg]

theorem unit (A : Matrix α α ℂ) (C : Matrix α β ℂ)
    (B : Matrix β α ℂ) (D : Matrix β β ℂ) (hA : IsUnit A) (hD : IsUnit D) :
    IsUnit (matrix A C B D) := by
  rw [factor]
  exact (Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨hA,isUnit_one⟩).mul
    (Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one,Matrix.isUnit_nonsing_inv_iff.mpr hD⟩)

theorem solve (A : Matrix α α ℂ) (C : Matrix α β ℂ)
    (B : Matrix β α ℂ) (D : Matrix β β ℂ) (hD : IsUnit D) :
    matrix A C B D*Matrix.fromBlocks (1 : Matrix α α ℂ) 0 B D=
      Matrix.fromBlocks A C 0 (1 : Matrix β β ℂ) := by
  have hi := Matrix.nonsing_inv_mul D ((Matrix.isUnit_iff_isUnit_det _).mp hD)
  simp [matrix,Matrix.fromBlocks_multiply,Matrix.mul_assoc,hi]

end ExactFourier.Pivot

end

section
namespace ExactFourier.MatrixPrice

theorem pair_le_two_of_entry (p : MatrixPrice) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : IsUnit A) (ha : A 0 0≠0) : p.value A≤2 := by
  let L := Matrix.transvection (1 : Fin 2) 0 (A 1 0/A 0 0)
  let U := Matrix.transvection (0 : Fin 2) 1 (A 0 1/A 0 0)
  let d : Fin 2 → ℂ := ![A 0 0,A.det/A 0 0]
  have hdet : A.det≠0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hA)
  have hd : ∀ i,d i≠0 := by intro i; fin_cases i <;> simp [d,ha,hdet]
  have hL : IsUnit L := transvection_isUnit _ _ (by decide) _
  have hU : IsUnit U := transvection_isUnit _ _ (by decide) _
  have hD : IsUnit (Matrix.diagonal d) := Matrix.isUnit_diagonal.mpr
    (Pi.isUnit_iff.mpr (fun i => isUnit_iff_ne_zero.mpr (hd i)))
  have he : A=L*(Matrix.diagonal d*U) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L,U,d,Matrix.mul_apply,Fin.sum_univ_two,Matrix.diagonal_apply,
        Matrix.transvection,Matrix.single,Matrix.one_apply,Matrix.det_fin_two] <;>
      field_simp ; ring
  have hp := p.mul_le L (Matrix.diagonal d*U) hL (hD.mul hU)
  have hm := p.monomial U (Matrix.diagonal d) 1 hU (MonomialMatrix.diagonal d hd) MonomialMatrix.one
  rw [mul_one] at hm
  rw [← he,hm] at hp
  have hl := p.transvection_le_one (1 : Fin 2) 0 (by decide) (A 1 0/A 0 0)
  have hu := p.transvection_le_one (0 : Fin 2) 1 (by decide) (A 0 1/A 0 0)
  change p.value L≤1 at hl
  change p.value U≤1 at hu
  linarith

theorem pair_le_two (p : MatrixPrice) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : IsUnit A) : p.value A≤2 := by
  by_cases ha : A 0 0≠0
  · exact p.pair_le_two_of_entry A hA ha
  · have ha0 : A 0 0=0 := not_ne_iff.mp ha
    have hc : A 1 0≠0 := by
      intro hc
      have hd := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hA)
      apply hd
      simp [Matrix.det_fin_two,ha0,hc]
    let e : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    have hB : IsUnit (A.submatrix e (Equiv.refl _)) :=
      (Matrix.isUnit_submatrix_equiv e (Equiv.refl _)).mpr hA
    have hp := p.pair_le_two_of_entry (A.submatrix e (Equiv.refl _)) hB
      (by simpa [e,Matrix.submatrix_apply] using hc)
    rwa [p.submatrix_equiv A hA e (Equiv.refl _)] at hp

end ExactFourier.MatrixPrice

end

section
namespace ExactFourier
open scoped Kronecker
variable {β : Type} [Fintype β] [DecidableEq β]

theorem pairLayer_eq
    {β : Type} [Fintype β] [DecidableEq β] (A : Matrix (Fin 2) (Fin 2) ℂ) :
    pairLayer (β := β) A=Matrix.fromBlocks (A 0 0•1) (A 0 1•1) (A 1 0•1) (A 1 1•1) := by
  ext i j
  cases i <;> cases j <;> rfl

theorem pairLayer_unit (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : IsUnit A) :
    IsUnit (pairLayer (β := β) A) :=
  TensorTools.unit_reindex _ _ (TensorTools.unit_tensor _ _ hA isUnit_one)

namespace MatrixPrice
theorem pair_layer (p : MatrixPrice) (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : IsUnit A) :
    p.value (pairLayer (β := β) A)≤2*Fintype.card β := by
  rw [pairLayer,p.reindex _ _ (TensorTools.unit_tensor _ _ hA isUnit_one),
    p.tensor _ _ hA isUnit_one,p.one,mul_zero,add_zero]
  have h := mul_le_mul_of_nonneg_left (p.pair_le_two A hA) (Nat.cast_nonneg (Fintype.card β) : (0:ℝ)≤_)
  nlinarith only [h]
end MatrixPrice
end ExactFourier

end

section
namespace ExactFourier
open Polynomial
variable {α : Type} [Fintype α] [DecidableEq α]

theorem exists_invertible_evaluation (G : Matrix α α (Polynomial ℂ)) (z0 : ℂ)
    (hG : IsUnit (G.map (eval z0))) (E : Finset ℂ) :
    ∃ s : ℂ,s∉E ∧ IsUnit (G.map (eval s)) := by
  classical
  have hd : G.det≠0 := by
    intro he
    have hdu := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hG)
    apply hdu
    have hh := RingHom.map_det (evalRingHom z0) G
    rw [he,map_zero] at hh
    exact hh.symm
  obtain ⟨s,hs⟩ := (E∪G.det.roots.toFinset).exists_notMem
  refine ⟨s,fun h => hs (Finset.mem_union_left _ h),?_⟩
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  intro he
  apply hs
  apply Finset.mem_union_right
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots hd).mpr
  have hh := RingHom.map_det (evalRingHom s) G
  exact hh.trans he

end ExactFourier

end

section
namespace ExactFourier.Pivot
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem side_eq
    {α : Type} {β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (L : Matrix (Fin 2) (Fin 2) ℂ) :
    side (α := α) (β := β) L=
      Matrix.fromBlocks (Matrix.fromBlocks (1 : Matrix α α ℂ) 0 0 (L 0 0•1))
        (Matrix.fromRows 0 (L 0 1•1)) (Matrix.fromCols 0 (L 1 0•1)) (L 1 1•1) := by
  rw [side,pairLayer_eq]
  ext i j
  rcases i with (i|i)|i <;> rcases j with (j|j)|j <;> rfl

theorem side_unit (L : Matrix (Fin 2) (Fin 2) ℂ) (hL : IsUnit L) :
    IsUnit (side (α := α) (β := β) L) :=
  TensorTools.unit_reindex _ _ (Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one,pairLayer_unit L hL⟩)

theorem side_price (p : MatrixPrice) (L : Matrix (Fin 2) (Fin 2) ℂ) (hL : IsUnit L) :
    p.value (side (α := α) (β := β) L)≤2*Fintype.card β := by
  rw [side,p.reindex _ _ (Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one,pairLayer_unit L hL⟩),
    p.directSum _ _ isUnit_one (pairLayer_unit L hL),p.one,zero_add]
  exact p.pair_layer L hL

theorem middle_eq
    {α : Type} {β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (A : Matrix α α ℂ) (C : Matrix α β ℂ)
    (B : Matrix β α ℂ) (D : Matrix β β ℂ) :
    middle A C B D=Matrix.fromBlocks (Matrix.fromBlocks A 0 0 (1 : Matrix β β ℂ))
      (Matrix.fromRows C 0) (Matrix.fromCols B 0) D := by
  ext i j
  rcases i with (i|i)|i <;> rcases j with (j|j)|j <;> rfl

theorem P_unit (b : ℂ) (hb : b≠1) : IsUnit (P b) := by
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  simpa [P,Matrix.det_fin_two] using sub_ne_zero.mpr hb

theorem Q_unit (b : ℂ) : IsUnit (Q b) := by
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  have he : (Q b).det=(-1 : ℂ) := by simp [Q,Matrix.det_fin_two]; ring
  rw [he]; exact neg_ne_zero.mpr one_ne_zero

theorem cell_eq (A : Matrix α α ℂ) (C : Matrix α β ℂ)
    (B : Matrix β α ℂ) (D : Matrix β β ℂ) (b : ℂ) :
    cell A C B D b=side (Q b)*middle A C B D*side (P b) := by
  rw [side_eq,side_eq,middle_eq]
  simp only [cell,data,co,bo,state,P,Q,        Matrix.fromBlocks_multiply,Matrix.fromCols_mul_fromRows,
    Matrix.fromRows_mul,Matrix.mul_fromCols,Matrix.fromCols_mul_fromBlocks,
    Matrix.fromBlocks_mul_fromRows,    Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,Matrix.zero_mul,Matrix.mul_zero,
    add_zero,zero_add]
  ext i j
  rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
    simp [Matrix.fromBlocks,Matrix.fromRows,Matrix.fromCols,Sum.elim,sub_smul,smul_sub,
      Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,Matrix.neg_apply] <;> ring

end ExactFourier.Pivot

end

section
namespace ExactFourier.Pivot
open Polynomial
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem cell_unit (A : Matrix α α ℂ) (C : Matrix α β ℂ)
    (B : Matrix β α ℂ) (D : Matrix β β ℂ) (b : ℂ) (hb : b≠1)
    (hK : IsUnit (Matrix.fromBlocks A C B D)) : IsUnit (cell A C B D b) := by
  rw [cell_eq]
  exact ((side_unit _ (Q_unit b)).mul (TensorTools.unit_reindex _ _
    (Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨hK,isUnit_one⟩))).mul (side_unit _ (P_unit b hb))

theorem cell_price (p : MatrixPrice) (A : Matrix α α ℂ) (C : Matrix α β ℂ)
    (B : Matrix β α ℂ) (D : Matrix β β ℂ) (b : ℂ) (hb : b≠1)
    (hK : IsUnit (Matrix.fromBlocks A C B D)) :
    p.value (cell A C B D b)≤p.value (Matrix.fromBlocks A C B D)+4*Fintype.card β := by
  have hm : IsUnit (middle A C B D) := TensorTools.unit_reindex _ _
    (Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨hK,isUnit_one⟩)
  have hq : IsUnit (side (α := α) (β := β) (Q b)) := side_unit _ (Q_unit b)
  have hp : IsUnit (side (α := α) (β := β) (P b)) := side_unit _ (P_unit b hb)
  have h1 := p.mul_le _ _ (hq.mul hm) hp
  have h2 := p.mul_le _ _ hq hm
  have h3 := side_price (α := α) (β := β) p (Q b) (Q_unit b)
  have h4 := side_price (α := α) (β := β) p (P b) (P_unit b hb)
  have he : p.value (middle A C B D)=p.value (Matrix.fromBlocks A C B D) := by
    rw [middle,p.reindex _ _ (Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨hK,isUnit_one⟩),p.identity_pad _ hK]
  rw [← cell_eq] at h1
  rw [he] at h2
  linarith

theorem choose_data (A : Matrix α α ℂ) (C : Matrix α β ℂ)
    (B : Matrix β α ℂ) (D : Matrix β β ℂ)
    (hK : IsUnit (Matrix.fromBlocks A C B D)) :
    ∃ b : ℂ,b≠0 ∧ b≠1 ∧ IsUnit (data A C B D b) := by
  classical
  let K := Matrix.fromBlocks A C B D
  let J := Matrix.fromBlocks (0 : Matrix α α ℂ) (0 : Matrix α β ℂ) (-B) (1-D)
  let G : Matrix (α⊕β) (α⊕β) (Polynomial ℂ) := fun i j => Polynomial.C (K i j)+X*Polynomial.C (J i j)
  have he (b : ℂ) : G.map (eval b)=data A C B D b := by
    ext i j
    change eval b (G i j)=data A C B D b i j
    cases i <;> cases j <;> simp [G,K,J,data,Matrix.fromBlocks,Sum.elim,sub_smul] <;> ring
  have h0 : IsUnit (G.map (eval 0)) := by
    rw [he]; simpa [data] using hK
  obtain ⟨b,hb,hu⟩ := exists_invertible_evaluation G 0 h0 {0,1}
  have hb' : b≠0 ∧ b≠1 := by simpa using hb
  exact ⟨b,hb'.1,hb'.2,by rwa [he] at hu⟩

theorem denominator
    {β : Type} [Fintype β] [DecidableEq β] (D : Matrix β β ℂ) (b : ℂ) : 1-(1 : ℂ)•state D b=b•D := by
  simp [state]

theorem cell_feedback
    {α : Type} {β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (A : Matrix α α ℂ) (C : Matrix α β ℂ)
    (B : Matrix β α ℂ) (D : Matrix β β ℂ) (b : ℂ) (hb : b≠0) (hD : IsUnit D) :
    CellPoly.feedback (data A C B D b) (co C D b) (bo B D b) (state D b) 1=
      matrix A C B D := by
  have hi := Matrix.nonsing_inv_mul D ((Matrix.isUnit_iff_isUnit_det _).mp hD)
  have hj := Matrix.mul_nonsing_inv D ((Matrix.isUnit_iff_isUnit_det _).mp hD)
  have hinv : (b•D)⁻¹=b⁻¹•D⁻¹ := by
    apply Matrix.inv_eq_left_inv
    simp [smul_smul,hi,hb]
  have hCD : C*D⁻¹*D=C := by rw [Matrix.mul_assoc,hi,Matrix.mul_one]
  rw [CellPoly.feedback,denominator,hinv]
  simp only [data,co,bo,matrix,Matrix.fromRows_mul,
    Matrix.mul_smul,Matrix.smul_mul,
    smul_smul,Matrix.add_mul,Matrix.one_mul]
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.fromBlocks,Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,
      smul_sub,sub_smul,Matrix.mul_sub,Matrix.mul_one,      hj,hi,hCD,Matrix.one_mul] <;> field_simp <;> ring

end ExactFourier.Pivot

namespace ExactFourier.MatrixPrice
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem pivot_bound (p : MatrixPrice) (A : Matrix α α ℂ) (C : Matrix α β ℂ)
    (B : Matrix β α ℂ) (D : Matrix β β ℂ) (hA : IsUnit A) (hD : IsUnit D)
    (hK : IsUnit (Matrix.fromBlocks A C B D)) :
    p.value (Pivot.matrix A C B D)≤p.value (Matrix.fromBlocks A C B D)+4*Fintype.card β := by
  obtain ⟨b,hb0,hb1,hM⟩ := Pivot.choose_data A C B D hK
  have hden : IsUnit (1-(1 : ℂ)•Pivot.state D b) := by
    rw [Pivot.denominator]; exact scalar_unit _ hD _ hb0
  have hH : IsUnit (CellPoly.feedback (Pivot.data A C B D b) (Pivot.co C D b)
      (Pivot.bo B D b) (Pivot.state D b) 1) := by
    rw [Pivot.cell_feedback A C B D b hb0 hD]; exact Pivot.unit A C B D hA hD
  have hf := p.feedback (Pivot.data A C B D b) (Pivot.co C D b)
    (Pivot.bo B D b) (Pivot.state D b) 1 hM (Pivot.cell_unit A C B D b hb1 hK) hden hH
  rw [Pivot.cell_feedback A C B D b hb0 hD] at hf
  exact hf.trans (Pivot.cell_price p A C B D b hb1 hK)

end ExactFourier.MatrixPrice

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.SymmetricLaplacian
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
noncomputable section
namespace ExactFourier.LinearProduct
open Polynomial
variable {α : Type} [Fintype α] [DecidableEq α]

@[simp] theorem eval_factor
    {α : Type} [Fintype α] [DecidableEq α] (A : Matrix α α ℂ) (s : ℂ) :
    (factor A).map (evalRingHom s)=1+s•A := by
  rw [factor,Matrix.map_add _ (map_add (evalRingHom s)),CellPoly.map_smul]
  ext i j
  simp [Matrix.one_apply]

@[simp] theorem coeff_zero_factor (A : Matrix α α ℂ) :
    (factor A).map (fun f => f.coeff 0)=1 := by
  have he : (fun f : Polynomial ℂ => f.coeff 0)=evalRingHom 0 := by
    funext f; exact coeff_zero_eq_eval_zero f
  rw [he,eval_factor]; simp

@[simp] theorem eval_zero_product (L : List (Matrix α α ℂ)) :
    (product L).map (evalRingHom 0)=1 := by
  induction L with
  | nil => simp [product]
  | cons a L ih => rw [product,Matrix.map_mul,eval_factor,ih]; simp

@[simp] theorem coeff_zero_product (L : List (Matrix α α ℂ)) :
    (product L).map (fun f => f.coeff 0)=1 := by
  have he : (fun f : Polynomial ℂ => f.coeff 0)=evalRingHom 0 := by
    funext f; exact coeff_zero_eq_eval_zero f
  rw [he,eval_zero_product]

end ExactFourier.LinearProduct

end
end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.SparseSpectral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
noncomputable section
namespace ExactFourier.GraphReflection
open scoped ComplexOrder
variable {α : Type} [Fintype α] [DecidableEq α]

theorem swap_monomial
    {α : Type} [Fintype α] [DecidableEq α] : MonomialMatrix (swap (α := α)) := by
  refine ⟨Equiv.sumComm α α,fun _=>1,by simp,?_⟩
  intro i j; rcases i with i|i <;> rcases j with j|j <;> simp [swap,Matrix.one_apply]

theorem hadamard_square : hadamard (α := α)*hadamard=(2:ℂ)•1 := by
  simp [hadamard,Matrix.fromBlocks_multiply,← Matrix.fromBlocks_one,← two_smul ℂ (1 : Matrix α α ℂ),Matrix.fromBlocks_smul]

theorem hadamard_unit : IsUnit (hadamard (α := α)) := by
  apply isUnit_iff_exists_inv'.mpr
  refine ⟨(1/2:ℂ)•hadamard,?_⟩
  rw [Matrix.smul_mul,hadamard_square,smul_smul]
  norm_num

theorem hadamard_price (p : MatrixPrice) : p.value (hadamard (α := α))≤2*Fintype.card α := by
  let F : Matrix (Fin 2) (Fin 2) ℂ := !![1,1;1,-1]
  have hF : IsUnit F := by rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_fin_two]; norm_num [F]
  have he : hadamard (α := α)=pairLayer F := by rw [pairLayer_eq]; simp [hadamard,F]
  rw [he]; exact p.pair_layer F hF

theorem gram_unit (B : Matrix α α ℂ) (hB : ∀ i j,star (B i j)=B i j) : IsUnit (1+B.transpose*B) := by
  have he : B.conjTranspose=B.transpose := by ext i j; exact hB j i
  rw [← he]
  exact (Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self B)).isUnit

end ExactFourier.GraphReflection

end
end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.GraphBlocks
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
noncomputable section
namespace ExactFourier.GraphReflection
variable {α : Type} [Fintype α] [DecidableEq α]

theorem block_relations (B E F G H : Matrix α α ℂ) (hB : IsUnit B)
    (hp : graph B*(1+Matrix.fromBlocks E F G H)=1+Matrix.fromBlocks E F G H)
    (hm : (graph B).transpose*(1-Matrix.fromBlocks E F G H)=-(1-Matrix.fromBlocks E F G H)) :
    B*G=1+E ∧ B*(1+H)=F ∧ B.transpose*F=1-H ∧ B.transpose*(1-E)=G := by
  obtain ⟨unit, rfl⟩ := hB
  have h1 := congrArg Matrix.toBlocks₁₁ hp
  have h2 := congrArg Matrix.toBlocks₁₂ hp
  have h3 := congrArg Matrix.toBlocks₂₂ hm
  have h4 := congrArg Matrix.toBlocks₂₁ hm
  simp only [graph,← Matrix.fromBlocks_one,sub_eq_add_neg,Matrix.fromBlocks_add,
    Matrix.fromBlocks_transpose,Matrix.fromBlocks_neg,Matrix.fromBlocks_multiply,
    Matrix.toBlocks_fromBlocks₁₁,Matrix.toBlocks_fromBlocks₁₂,Matrix.toBlocks_fromBlocks₂₁,Matrix.toBlocks_fromBlocks₂₂,
    Matrix.transpose_zero,zero_mul,zero_add,add_zero,zero_add,mul_neg,neg_neg,neg_zero] at h1 h2 h3 h4
  exact ⟨h1,h2,by simpa [sub_eq_add_neg] using neg_inj.mp h3,by simpa [sub_eq_add_neg] using h4⟩

theorem offdiagonal_unit (B E F G H : Matrix α α ℂ) (hB : IsUnit B)
    (hreal : ∀ i j,star (B i j)=B i j)
    (hs : (Matrix.fromBlocks E F G H).IsSymm)
    (hp : graph B*(1+Matrix.fromBlocks E F G H)=1+Matrix.fromBlocks E F G H)
    (hm : (graph B).transpose*(1-Matrix.fromBlocks E F G H)=-(1-Matrix.fromBlocks E F G H)) :
    IsUnit F ∧ IsUnit G := by
  obtain ⟨h1,h2,h3,h4⟩ := block_relations B E F G H hB hp hm
  have hq := gram_unit B hreal
  have he : (1+B.transpose*B)*(1+H)=(2:ℂ)•1 := by
    calc
      _ = 1+H+B.transpose*(B*(1+H)) := by noncomm_ring
      _ = 1+H+(1-H) := by rw [h2,h3]
      _ = _ := by rw [two_smul]; abel
  have hhu : IsUnit (1+H) := by
    have hh : 1+H=(1+B.transpose*B)⁻¹*((2:ℂ)•1) := by
      apply hq.mul_left_cancel
      rw [← mul_assoc,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hq),one_mul,he]
    rw [hh]
    exact (Matrix.isUnit_nonsing_inv_iff.mpr hq).mul (MatrixPrice.scalar_unit _ isUnit_one 2 (by norm_num))
  have hf : IsUnit F := h2 ▸ hB.mul hhu
  refine ⟨hf,?_⟩
  have hgf : G=F.transpose := by
    have hh := congrArg Matrix.toBlocks₁₂ hs
    simpa [Matrix.fromBlocks_transpose] using congrArg Matrix.transpose hh
  rw [hgf]; exact (Matrix.isUnit_transpose _).mpr hf

end ExactFourier.GraphReflection

end
end

section
noncomputable section
namespace ExactFourier.GraphReflection
variable {α : Type} [Fintype α] [DecidableEq α]

theorem diagonalization (B E F G H : Matrix α α ℂ) (hB : IsUnit B) (hG : IsUnit G)
    (h1 : B*G=1+E) (h2 : B*(1+H)=F) (h3 : B.transpose*F=1-H) (h4 : B.transpose*(1-E)=G) :
    hadamard*(swap*Pivot.matrix F E H G)*hadamard⁻¹=
      Matrix.fromBlocks B 0 0 (-B.transpose⁻¹) := by
  let W : Matrix (α⊕α) (α⊕α) ℂ := Matrix.fromBlocks 1 0 H G
  let Z : Matrix (α⊕α) (α⊕α) ℂ := Matrix.fromBlocks 0 1 F E
  let D : Matrix (α⊕α) (α⊕α) ℂ := Matrix.fromBlocks B 0 0 (-B.transpose⁻¹)
  have hBt : IsUnit B.transpose := (Matrix.isUnit_transpose _).mpr hB
  have hi := Matrix.nonsing_inv_mul B.transpose ((Matrix.isUnit_iff_isUnit_det _).mp hBt)
  have h3' : B.transpose⁻¹*(1-H)=F := by rw [← h3,← mul_assoc,hi,one_mul]
  have h4' : B.transpose⁻¹*G=1-E := by rw [← h4,← mul_assoc,hi,one_mul]
  have hW : IsUnit W := Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one,hG⟩
  have hv : (swap*Pivot.matrix F E H G)*W=Z := by
    rw [mul_assoc,Pivot.solve F E H G hG]
    simp [swap,Z,Matrix.fromBlocks_multiply]
  have hz : hadamard*Z=D*hadamard*W := by
    dsimp only [hadamard,Z,D,W]
    simp only [Matrix.fromBlocks_multiply,mul_zero,one_mul,mul_one,
      zero_add,add_zero,neg_mul,mul_neg,neg_neg,neg_zero]
    have hh2 : B+B*H=F := by simpa [mul_add] using h2
    have hh3 : -B.transpose⁻¹+B.transpose⁻¹*H= -F := by rw [← h3',mul_sub,mul_one]; abel
    have hh4 : B.transpose⁻¹*G=1-E := h4'
    rw [h1,hh2,hh3,hh4]
    simp [sub_eq_add_neg,add_comm]
  have he : hadamard*(swap*Pivot.matrix F E H G)=D*hadamard := by
    apply hW.mul_right_cancel
    rw [mul_assoc,hv,hz]
  rw [he,mul_assoc,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hadamard_unit),mul_one]

theorem lower_bound_blocks_oai (p : MatrixPrice) (B E F G H : Matrix α α ℂ) (hB : IsUnit B)
    (hreal : ∀ i j,star (B i j)=B i j)
    (hR : IsUnit (Matrix.fromBlocks E F G H)) (hs : (Matrix.fromBlocks E F G H).IsSymm)
    (hp : graph B*(1+Matrix.fromBlocks E F G H)=1+Matrix.fromBlocks E F G H)
    (hm : (graph B).transpose*(1-Matrix.fromBlocks E F G H)=-(1-Matrix.fromBlocks E F G H)) :
    2*p.value B≤p.value (Matrix.fromBlocks E F G H)+8*Fintype.card α := by
  obtain ⟨hF,hG⟩ := offdiagonal_unit B E F G H hB hreal hs hp hm
  obtain ⟨h1,h2,h3,h4⟩ := block_relations B E F G H hB hp hm
  have hS : IsUnit (swap (α := α)) := MonomialMatrix.unit _ swap_monomial
  have heK : Matrix.fromBlocks E F G H*swap=Matrix.fromBlocks F E H G := by
    simp [swap,Matrix.fromBlocks_multiply]
  have hK : IsUnit (Matrix.fromBlocks F E H G) := heK ▸ hR.mul hS
  have hpK : p.value (Matrix.fromBlocks F E H G)=p.value (Matrix.fromBlocks E F G H) := by
    rw [← heK]
    simpa using p.monomial _ 1 swap hR MonomialMatrix.one swap_monomial
  have hP := Pivot.unit F E H G hF hG
  have hV := hS.mul hP
  have hpV : p.value (swap*Pivot.matrix F E H G)=p.value (Pivot.matrix F E H G) := by
    simpa using p.monomial _ swap 1 hP swap_monomial MonomialMatrix.one
  have hpivot := p.pivot_bound F E H G hF hG hK
  rw [hpK] at hpivot
  have hconj := p.conjugate_le hadamard (swap*Pivot.matrix F E H G) hadamard_unit hV
  rw [diagonalization B E F G H hB hG h1 h2 h3 h4,hpV] at hconj
  have hBt := (Matrix.isUnit_transpose _).mpr hB
  have hBi := Matrix.isUnit_nonsing_inv_iff.mpr hBt
  have hneg : p.value (-B.transpose⁻¹)=p.value B := by
    rw [show -B.transpose⁻¹=(-1:ℂ)•B.transpose⁻¹ by simp,
      p.scalar _ hBi _ (by norm_num),p.inverse _ hBt,p.transpose _ hB]
  rw [p.directSum B (-B.transpose⁻¹) hB hBi.neg,hneg] at hconj
  have hh := hadamard_price (α := α) p
  linarith

end ExactFourier.GraphReflection

end
end

end OAI
end

theorem OAI.ExactFourier.GraphReflection.lower_bound_blocks : type_of% @OAI.ExactFourier.GraphReflection.lower_bound_blocks_oai := @OAI.ExactFourier.GraphReflection.lower_bound_blocks_oai

end

section -- 49474a17-afe3-447a-ae41-57ab19f7fea7


section
-- module Solutions.OAIQW_ExactFourier.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. -/
section OAICompat434


end OAICompat434

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.Shears
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier











end ExactFourier

namespace ExactFourier







end ExactFourier

namespace ExactFourier











end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.Prices
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier













end ExactFourier

namespace ExactFourier





end ExactFourier

namespace ExactFourier









end ExactFourier

namespace ExactFourier
open scoped Kronecker

namespace MatrixPrice













end MatrixPrice
end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.PortMatrices
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

universe fourierU1 fourierU2

section
namespace ExactFourier
open scoped Kronecker

namespace Reindexed

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem unit (e : ι ≃ κ) (A : Matrix ι ι ℂ) (hA : IsUnit A) :
    IsUnit (Matrix.reindex e e A) := hA.map (Matrix.reindexAlgEquiv ℂ ℂ e)

theorem mul (e : ι ≃ κ) (A B : Matrix ι ι ℂ) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B :=
  (Matrix.reindexAlgEquiv ℂ ℂ e).map_mul A B

end Reindexed

namespace OnePort

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem reindex_first_all
    {α : Type} {β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (A : Matrix (α ⊕ PUnit) (α ⊕ PUnit) ℂ) :
    Matrix.reindex (splitRight (α ⊕ PUnit) β) (splitRight (α ⊕ PUnit) β)
      (A ⊗ₖ (1 : Matrix (PUnit ⊕ β) (PUnit ⊕ β) ℂ)) =
        Matrix.fromBlocks A 0 0 (A ⊗ₖ (1 : Matrix β β ℂ)) := by
  ext u v
  rcases u with u | ⟨u, b⟩ <;> rcases v with v | ⟨v, d⟩ <;>
    simp [Matrix.reindex_apply, splitRight, Matrix.one_apply]

theorem reindex_second_all
    {α : Type} {β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (B : Matrix (PUnit ⊕ β) (PUnit ⊕ β) ℂ) :
    Matrix.reindex (splitLeft α (PUnit ⊕ β)) (splitLeft α (PUnit ⊕ β))
      ((1 : Matrix (α ⊕ PUnit) (α ⊕ PUnit) ℂ) ⊗ₖ B) =
        Matrix.fromBlocks ((1 : Matrix α α ℂ) ⊗ₖ B) 0 0 B := by
  ext u v
  rcases u with ⟨a, u⟩ | u <;> rcases v with ⟨c, v⟩ | v <;>
    simp [Matrix.reindex_apply, splitLeft, Matrix.one_apply]

theorem first_factorization (A : Matrix (α ⊕ PUnit) (α ⊕ PUnit) ℂ) :
    firstSelected (β := β) A * firstRest A =
      A ⊗ₖ (1 : Matrix (PUnit ⊕ β) (PUnit ⊕ β) ℂ) := by
  apply (Matrix.reindex (splitRight (α ⊕ PUnit) β) (splitRight (α ⊕ PUnit) β)).injective
  rw [Reindexed.mul, reindex_first_all]
  simp [firstSelected, firstRest, Matrix.fromBlocks_multiply]

theorem second_factorization (B : Matrix (PUnit ⊕ β) (PUnit ⊕ β) ℂ) :
    secondRest (α := α) B * secondSelected B =
      (1 : Matrix (α ⊕ PUnit) (α ⊕ PUnit) ℂ) ⊗ₖ B := by
  apply (Matrix.reindex (splitLeft α (PUnit ⊕ β)) (splitLeft α (PUnit ⊕ β))).injective
  rw [Reindexed.mul, reindex_second_all]
  simp [secondSelected, secondRest, Matrix.fromBlocks_multiply]

theorem plane_first
    {α : Type} {β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (A : Matrix (α ⊕ PUnit) (α ⊕ PUnit) ℂ) :
    Matrix.reindex plane plane (firstSelected (β := β) A) =
      Matrix.fromBlocks (unionFirst A) 0 0 (1 : Matrix (α × β) (α × β) ℂ) := by
  ext u v
  rcases u with ((u | u) | u) | ⟨u, b⟩ <;>
    rcases v with ((v | v) | v) | ⟨v, d⟩ <;>
    simp [Matrix.reindex_apply, plane, firstSelected, splitRight, unionFirst,
      Matrix.one_apply]

theorem plane_second
    {α : Type} {β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (B : Matrix (PUnit ⊕ β) (PUnit ⊕ β) ℂ) :
    Matrix.reindex plane plane (secondSelected (α := α) B) =
      Matrix.fromBlocks (unionSecond B) 0 0 (1 : Matrix (α × β) (α × β) ℂ) := by
  ext u v
  rcases u with ((u | u) | u) | ⟨u, b⟩ <;>
    rcases v with ((v | v) | v) | ⟨v, d⟩ <;>
    simp [Matrix.reindex_apply, plane, secondSelected, splitLeft, unionSecond,
      Matrix.one_apply]

theorem selected_unit (A : Matrix (α ⊕ PUnit) (α ⊕ PUnit) ℂ)
    (B : Matrix (PUnit ⊕ β) (PUnit ⊕ β) ℂ) (hA : IsUnit A) (hB : IsUnit B) :
    IsUnit (firstSelected (β := β) A) ∧ IsUnit (secondSelected (α := α) B) := by
  constructor
  · exact Reindexed.unit _ _ (Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨hA, isUnit_one⟩)
  · exact Reindexed.unit _ _ (Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one, hB⟩)

theorem rest_unit (A : Matrix (α ⊕ PUnit) (α ⊕ PUnit) ℂ)
    (B : Matrix (PUnit ⊕ β) (PUnit ⊕ β) ℂ) (hA : IsUnit A) (hB : IsUnit B) :
    IsUnit (firstRest (β := β) A) ∧ IsUnit (secondRest (α := α) B) := by
  constructor
  · exact Reindexed.unit _ _ (Matrix.isUnit_fromBlocks_zero₂₁.mpr
      ⟨isUnit_one, Matrix.IsUnit.kronecker hA isUnit_one⟩)
  · exact Reindexed.unit _ _ (Matrix.isUnit_fromBlocks_zero₂₁.mpr
      ⟨Matrix.IsUnit.kronecker isUnit_one hB, isUnit_one⟩)

theorem union_unit (A : Matrix (α ⊕ PUnit) (α ⊕ PUnit) ℂ)
    (B : Matrix (PUnit ⊕ β) (PUnit ⊕ β) ℂ) (hA : IsUnit A) (hB : IsUnit B) :
    IsUnit (unionFirst (β := β) A) ∧ IsUnit (unionSecond (α := α) B) := by
  constructor
  · exact Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨hA, isUnit_one⟩
  · exact Reindexed.unit _ _ (Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one, hB⟩)

theorem product_isUnit (A : Matrix (α ⊕ PUnit) (α ⊕ PUnit) ℂ)
    (B : Matrix (PUnit ⊕ β) (PUnit ⊕ β) ℂ) (hA : IsUnit A) (hB : IsUnit B) :
    IsUnit (product A B) := (union_unit A B hA hB).2.mul (union_unit A B hA hB).1

theorem union_prices (p : MatrixPrice) (A : Matrix (α ⊕ PUnit) (α ⊕ PUnit) ℂ)
    (B : Matrix (PUnit ⊕ β) (PUnit ⊕ β) ℂ) (hA : IsUnit A) (hB : IsUnit B) :
    p.value (unionFirst (β := β) A) = p.value A ∧
      p.value (unionSecond (α := α) B) = p.value B := by
  constructor
  · exact p.identity_pad A hA
  · unfold unionSecond
    rw [p.reindex _ _ (Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one, hB⟩),
      p.directSum 1 B isUnit_one hB, p.one, zero_add]

theorem rest_prices (p : MatrixPrice) (A : Matrix (α ⊕ PUnit) (α ⊕ PUnit) ℂ)
    (B : Matrix (PUnit ⊕ β) (PUnit ⊕ β) ℂ) (hA : IsUnit A) (hB : IsUnit B) :
    p.value (firstRest (β := β) A) = Fintype.card β * p.value A ∧
      p.value (secondRest (α := α) B) = Fintype.card α * p.value B := by
  constructor
  · unfold firstRest
    rw [p.reindex _ _ (Matrix.isUnit_fromBlocks_zero₂₁.mpr
      ⟨isUnit_one, Matrix.IsUnit.kronecker hA isUnit_one⟩),
      p.directSum _ _ isUnit_one (Matrix.IsUnit.kronecker hA isUnit_one),
      p.one, p.tensor A 1 hA isUnit_one, p.one]
    ring
  · unfold secondRest
    rw [p.reindex _ _ (Matrix.isUnit_fromBlocks_zero₂₁.mpr
      ⟨Matrix.IsUnit.kronecker isUnit_one hB, isUnit_one⟩),
      p.identity_pad _ (Matrix.IsUnit.kronecker isUnit_one hB),
      p.tensor 1 B isUnit_one hB, p.one]
    ring

theorem selected_product_price (p : MatrixPrice) (A : Matrix (α ⊕ PUnit) (α ⊕ PUnit) ℂ)
    (B : Matrix (PUnit ⊕ β) (PUnit ⊕ β) ℂ) (hA : IsUnit A) (hB : IsUnit B) :
    p.value (secondSelected B * firstSelected A) = p.value (product A B) := by
  have hs := selected_unit A B hA hB
  have hu := product_isUnit A B hA hB
  rw [← p.reindex plane _ (hs.2.mul hs.1), Reindexed.mul, plane_first, plane_second]
  simpa [Matrix.fromBlocks_multiply, product] using p.identity_pad (product A B) hu

theorem price (p : MatrixPrice) (A : Matrix (α ⊕ PUnit) (α ⊕ PUnit) ℂ)
    (B : Matrix (PUnit ⊕ β) (PUnit ⊕ β) ℂ) (hA : IsUnit A) (hB : IsUnit B) :
    p.value (product A B) = p.value A + p.value B := by
  have hU := union_unit A B hA hB
  have hS := selected_unit A B hA hB
  have hR := rest_unit A B hA hB
  have hUp := union_prices p A B hA hB
  have hRp := rest_prices p A B hA hB
  have hSp := selected_product_price p A B hA hB
  apply le_antisymm
  · have h := p.mul_le _ _ hU.2 hU.1
    change p.value (product A B) ≤ _ at h
    rw [hUp.1, hUp.2] at h
    linarith
  · have hf : secondRest B * (secondSelected B * firstSelected A) * firstRest A = A ⊗ₖ B := by
      calc
        _ = (secondRest B * secondSelected B) * (firstSelected A * firstRest A) := by
          simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [second_factorization, first_factorization, ← Matrix.mul_kronecker_mul,
            one_mul, mul_one]
    have h1 := p.mul_le (secondRest B * (secondSelected B * firstSelected A))
      (firstRest A) (hR.2.mul (hS.2.mul hS.1)) hR.1
    have h2 := p.mul_le (secondRest B) (secondSelected B * firstSelected A)
      hR.2 (hS.2.mul hS.1)
    rw [hf, p.tensor A B hA hB] at h1
    rw [hRp.1] at h1
    rw [hRp.2, hSp] at h2
    simp only [Fintype.card_sum, Fintype.card_punit, Nat.cast_add, Nat.cast_one] at h1
    nlinarith

end OnePort
end ExactFourier

namespace ExactFourier







end ExactFourier

namespace ExactFourier



















end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.LinearDAG
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier







end ExactFourier

namespace ExactFourier



end ExactFourier

namespace ExactFourier





end ExactFourier

namespace ExactFourier



end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.TensorTools
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/-! Exact finite tensor and disjoint-block constructions for the triangular
monotonicity experiment in 05-corners:130–201. -/
namespace ExactFourier
open scoped Kronecker BigOperators
namespace TensorTools

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

 

 

 



end TensorTools
end ExactFourier

end

section
/-! Two cell programs sharing only their persistent state space. Unlike the
triangular experiment, no invertibility of the state block is assumed. -/
namespace ExactFourier
open TensorTools
namespace CellJoin
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]







end CellJoin
end ExactFourier

end

section
namespace ExactFourier.Triangular
open scoped Kronecker BigOperators
open TensorTools

variable {α β σ κ : Type} [Fintype α] [Fintype β] [Fintype σ] [Fintype κ]
  [DecidableEq α] [DecidableEq β] [DecidableEq σ] [DecidableEq κ]

 

 

 

 

end ExactFourier.Triangular

end

section
/-! Whole-row-block compression used in the proof of triangular monotonicity
(05-corners.tex:145–209). Only the block-copy index is changed; individual rows
of a spatial block are never independently mixed. -/
namespace ExactFourier.RowCompression
open scoped BigOperators

section Splitting
variable {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F]





end Splitting
section Matrices
variable {K α β : Type*} [Field K] [Fintype α] [DecidableEq α]





end Matrices
end ExactFourier.RowCompression

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.SparseShear
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/-! Sparse whole-block cancellations in triangular monotonicity. -/
namespace ExactFourier
open scoped BigOperators

namespace MatrixPrice
variable (p : MatrixPrice)
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]









end MatrixPrice
end ExactFourier

end

section
/-! Normalized whole-row-block tensor recursion and its sparse generators.
The change of basis acts only on the call index, as in corner:eq:actual-row-block. -/
namespace ExactFourier.Triangular
open scoped Kronecker BigOperators
open TensorTools
variable {α β σ κ : Type} [Fintype α] [Fintype β] [Fintype σ] [Fintype κ]
  [DecidableEq α] [DecidableEq β] [DecidableEq σ] [DecidableEq κ]















end ExactFourier.Triangular

end

section
namespace ExactFourier.Triangular
open scoped Kronecker BigOperators
open TensorTools

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]













end ExactFourier.Triangular

end

section
namespace ExactFourier.Triangular
open scoped Kronecker BigOperators
open TensorTools
variable {α σ κ : Type} [Fintype α] [Fintype σ] [Fintype κ]
  [DecidableEq α] [DecidableEq σ] [DecidableEq κ]











end ExactFourier.Triangular

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.Triangular
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/-! Triangular monotonicity, 05-corners:116–209. The arbitrary block-copy basis
change is paid on both sides and cancels exactly, not estimated or assumed free. -/
namespace ExactFourier
open scoped Kronecker BigOperators
open Triangular TensorTools
namespace MatrixPrice
variable (p : MatrixPrice)
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]







end MatrixPrice
end ExactFourier

end

section
/-! Exact coefficient-basis truncation, as used in the time cascade and feedback
proof on the path to the absent finite-win main theorem. Time comes first. -/

namespace ExactFourier.CoefficientTime
open scoped BigOperators Kronecker















end ExactFourier.CoefficientTime

end

section
namespace ExactFourier
open scoped BigOperators
open TensorTools

namespace MatrixPrice
variable (p : MatrixPrice) {α : Type} [Fintype α] [DecidableEq α]





end MatrixPrice
end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.StreamSeries
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/-! The finite-coefficient meaning of the cell transfer H(z). The geometric
resolvent is defined coefficientwise, without assumptions on D. -/
namespace ExactFourier
open scoped BigOperators
namespace CellSeries
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]





end CellSeries
end ExactFourier

end

section
/-! Literal finite cell word, one persistent state carried through t fresh data
blocks. All coordinates are allowed arbitrary initial values. -/
namespace ExactFourier
open TensorTools CoefficientTime
open scoped BigOperators
namespace CellStream
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]





variable (M : Matrix α α ℂ) (C : Matrix α β ℂ) (B : Matrix β α ℂ) (D : Matrix β β ℂ)









end CellStream
end ExactFourier

end

section
/-! Sequential tensor-axis programs share the full data space but have disjoint
persistent state spaces. The ordering of all noncommuting factors is explicit. -/
namespace ExactFourier
open TensorTools
namespace AxisJoin
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]







end AxisJoin
end ExactFourier

end

section
/-! Parallel lifts of a finite stream. Time remains outermost, and no additional
coordinates are inserted. -/
namespace ExactFourier
open CoefficientTime TensorTools
open scoped Kronecker
namespace TimeLifts
variable {σ ρ α β : Type} [Fintype σ] [Fintype ρ] [Fintype α] [Fintype β]
  [DecidableEq σ] [DecidableEq ρ] [DecidableEq α] [DecidableEq β]














end TimeLifts
end ExactFourier

end

section
/-! The same exact tensor index for scalar, polynomial, and series matrices.
The zero tensor power has one coordinate and is identity. -/
namespace ExactFourier
open scoped Kronecker BigOperators
open Triangular TensorTools
namespace TensorAxis

variable {α : Type} [Fintype α] [DecidableEq α]
variable {R S : Type} [CommSemiring R] [CommSemiring S]







end TensorAxis
end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.CascadeWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier
open scoped Kronecker BigOperators
open TensorAxis CoefficientTime TensorTools
namespace Cascade

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]





variable (M : Matrix α α ℂ) (C : Matrix α β ℂ) (B : Matrix β α ℂ) (D : Matrix β β ℂ)







end Cascade
end ExactFourier

end

section
/-! Polynomial clearing for the cascade (05-corners:327–369). No inverse of D
and no genericity of evaluation points is used. -/
namespace ExactFourier
namespace CellPoly
open Polynomial
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]




















end CellPoly
end ExactFourier

end

section
namespace ExactFourier
open scoped Kronecker
open TensorAxis
namespace Cascade
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable {R : Type} [CommSemiring R]









end Cascade
end ExactFourier

end

section
namespace ExactFourier
open scoped BigOperators Kronecker
namespace PolynomialMatrix
variable {ι κ τ υ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype υ]











end PolynomialMatrix
namespace Cascade
open PolynomialMatrix TensorAxis
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]





end Cascade
end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.CircuitExtensions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier









end ExactFourier

end

section
/-! Finite-index wrappers for the exact charged DAG model. These are used for the
state-clearing tensor-axis maps in the cascade and coefficient boundary cost. -/
namespace ExactFourier
open scoped BigOperators Kronecker

namespace TypedDAG
variable {ι κ τ υ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype υ]


























end TypedDAG
end ExactFourier

end

section
/-! Charged scalar DAGs for the tensor-axis local maps used in the cascade. -/
namespace ExactFourier
open scoped Kronecker
namespace TypedDAG
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]





variable {α : Type} [Fintype α] [DecidableEq α]





end TypedDAG
end ExactFourier

end

section
/-! Exact charged reconstruction of coefficient vectors from finitely many
scalar evaluations. All interpolation constants are prechosen and charged;
no pole avoidance or analytic limit is used. -/
namespace ExactFourier
open scoped BigOperators
namespace PolynomialDAG
variable {ι κ : Type} [Fintype ι] [Fintype κ]













end PolynomialDAG
end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.ClearedCircuit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/-! The O_K(k² n^k) evaluation DAG and O_K((k+1)³ n^k) coefficient
DAG for the literal polynomial state correction, uniform in truncation length. -/
namespace ExactFourier
open scoped Kronecker
open TensorAxis TypedDAG PolynomialDAG
namespace Cascade
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]







end Cascade
end ExactFourier

end

section
/-! Exact finite elimination of initial-state contamination. No corner principle
is used: only the already proved triangular monotonicity and dirty shear replay. -/
namespace ExactFourier
open scoped Kronecker BigOperators

namespace TypedDAG
variable {ι κ : Type} [Fintype ι] [Fintype κ]




end TypedDAG

namespace MatrixPrice
variable (p : MatrixPrice) {α β : Type} [Fintype α] [Fintype β]
  [DecidableEq α] [DecidableEq β]



end MatrixPrice
end ExactFourier

end

section
/-! Radix-two algebra used by the scalar-convolution bound in the missing main
proof. This is the ordinary O(n log n) support algorithm, NOT a main saving. -/
namespace ExactFourier.RadixTwo
open scoped BigOperators
open Polynomial























end ExactFourier.RadixTwo

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.FFTCircuit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/-! The exact radix-two DAG needed by scalar convolution in the missing main proof.
All multiplies by the roots and normalization scalars are charged. -/
namespace ExactFourier.RadixTwo
open scoped BigOperators



end ExactFourier.RadixTwo

end

section
/-! The uniform scalar-convolution main dependency. All operations are charged;
truncated series and constants may vary with the requested length. -/
namespace ExactFourier.ScalarConvolution
open Polynomial CoefficientTime RadixTwo
open scoped BigOperators

















end ExactFourier.ScalarConvolution

end

section
/-! Unsigned scalar preprocessing and exact elimination of the cleared
initial-state response, using triangular monotonicity only. -/
namespace ExactFourier
open scoped Kronecker
open CoefficientTime TensorTools
namespace CoefficientTime
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]





end CoefficientTime
namespace MatrixPrice
variable (p : MatrixPrice) {α β : Type} [Fintype α] [Fintype β]
  [DecidableEq α] [DecidableEq β]



end MatrixPrice
end ExactFourier

end

section
namespace ExactFourier
open scoped Kronecker
open TensorAxis CoefficientTime PolynomialDAG
namespace Cascade
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]







end Cascade
end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.Boundary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier.Boundary
open Polynomial
open scoped BigOperators





















end ExactFourier.Boundary

end

section
/-! Literal relation between modulus multiplication and the supported correction.
This is the missing interface at 06-feedback:86--196, not an assumed theorem.
Noncommutative coefficient matrices remain ordered J_i G_j. -/
namespace ExactFourier.Boundary
open Polynomial
open CoefficientTime
open scoped Kronecker BigOperators











end ExactFourier.Boundary

namespace ExactFourier.Boundary
open Polynomial CoefficientTime
open scoped Kronecker BigOperators













end ExactFourier.Boundary

namespace ExactFourier.Boundary
open Polynomial CoefficientTime
open scoped Kronecker BigOperators



end ExactFourier.Boundary

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.CascadeLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/-! The real limit used by the cascade-to-corner argument. Only the fixed real
prices are compared; no continuity of a price functional is used. -/
namespace ExactFourier
open Filter Topology





end ExactFourier

end

section
/-! Invertible corners in block form, obtained from the exact uniform cascade,
not by deleting paid coordinates or assuming price continuity. -/
namespace ExactFourier
open TensorAxis CoefficientTime
namespace MatrixPrice
variable (p : MatrixPrice)
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]



end MatrixPrice
end ExactFourier

end

section
/-! Literal arbitrary invertible square submatrix theorem, and its one-way DAG
corollary. Independent permutations use only the standing monomial law. -/
namespace ExactFourier
namespace MatrixPrice
variable (p : MatrixPrice)
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]



end MatrixPrice

namespace MatrixPrice
variable (p : MatrixPrice)
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]





end MatrixPrice

namespace TypedDAG
variable {ι : Type} [Fintype ι] [DecidableEq ι]

end TypedDAG
end ExactFourier

end

section
/-! Charged common-generator circuits for the active coefficient boundary.
Generator outputs are shared across output times; every scalar weight is charged. -/
namespace ExactFourier
open scoped BigOperators
namespace TypedDAG
variable {α β γ ι : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype ι]







end TypedDAG
end ExactFourier

end

section
/-! Uniform O((k+1)^2 n^k) DAGs for each tensor coefficient, with no
invertibility assumptions at interpolation nodes. -/
namespace ExactFourier
open TensorAxis PolynomialDAG PolynomialMatrix
namespace Boundary
variable {α : Type} [Fintype α] [DecidableEq α]



end Boundary
end ExactFourier

end

section
/-! The exact disjoint active set and its direct-summand price. -/
namespace ExactFourier.Boundary
open scoped BigOperators



variable {ι : Type} [Fintype ι] [DecidableEq ι]





end ExactFourier.Boundary

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.BoundaryActiveCircuit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/-! Common ordered spatial generators for the active boundary DAG. Scalar
weights may be arbitrarily large and depend on the modulus; every use is charged. -/
namespace ExactFourier.Boundary
open scoped BigOperators
open TensorAxis PolynomialMatrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]





end ExactFourier.Boundary

end

section
/-! Uniform sixth-degree active correction bound. No inverse evaluation circuit
and no bound on scalar interpolation weights is used. -/
namespace ExactFourier.Boundary
open TensorAxis PolynomialMatrix
variable {α : Type} [Fintype α] [DecidableEq α]





end ExactFourier.Boundary

end

section
/-! Uniform scalar-prefix price; the untouched suffix is restored literally. -/
namespace ExactFourier.ScalarConvolution
open CoefficientTime







end ExactFourier.ScalarConvolution

end

section
namespace ExactFourier.MatrixPrice
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]











end ExactFourier.MatrixPrice

end

section
/-! Uniform coefficient-boundary comparison, 06-feedback:20--46. All modulus
coefficients are literal charged constants. The estimate even holds at short
lengths; its intended use is t>k*deg G. -/
namespace ExactFourier.Boundary
open PolynomialMatrix TensorAxis CoefficientTime
open scoped Kronecker
variable {α : Type} [Fintype α] [DecidableEq α]



end ExactFourier.Boundary

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.PolynomialClearing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier
open TensorAxis CoefficientTime
open scoped Kronecker
namespace Boundary
variable {α : Type} [Fintype α] [DecidableEq α]





end Boundary
end ExactFourier

end

section
/-! Exact finite Taylor change of coefficient basis. -/
namespace ExactFourier.Taylor
open Polynomial
open scoped BigOperators Kronecker











variable {α : Type} [Fintype α] [DecidableEq α]



end ExactFourier.Taylor

end

section
namespace ExactFourier.Taylor
open Polynomial CoefficientTime
open scoped Kronecker





variable {α : Type} [Fintype α] [DecidableEq α]







end ExactFourier.Taylor

end

section
namespace ExactFourier.CellPoly
open Polynomial
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]











end ExactFourier.CellPoly

end

section
/-! The real limit used by the boundary comparison argument. Only the fixed real
prices are compared; no continuity of a price functional is used. -/
namespace ExactFourier
open Filter Topology





end ExactFourier

end

section
/-! The literal feedback law; the state block D is not assumed invertible.
The limiting inequalities compare fixed matrix prices, never their continuity. -/
namespace ExactFourier.MatrixPrice
open TensorAxis CoefficientTime Polynomial
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]



end ExactFourier.MatrixPrice

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.PivotAlgebra
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier.Pivot
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]





theorem involutive
    {α : Type} {β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (A : Matrix α α ℂ) (C : Matrix α β ℂ)
    (B : Matrix β α ℂ) (D : Matrix β β ℂ) (hD : IsUnit D) :
    matrix (A-C*D⁻¹*B) (C*D⁻¹) (-D⁻¹*B) D⁻¹=Matrix.fromBlocks A C B D := by
  have hi := Matrix.nonsing_inv_mul D ((Matrix.isUnit_iff_isUnit_det _).mp hD)
  have hj := Matrix.mul_nonsing_inv D ((Matrix.isUnit_iff_isUnit_det _).mp hD)
  have hii := Matrix.nonsing_inv_nonsing_inv D ((Matrix.isUnit_iff_isUnit_det _).mp hD)
  simp [matrix,hii,Matrix.mul_assoc,hi]
  rw [← Matrix.mul_assoc,hj,Matrix.one_mul]

theorem schur_unit (A : Matrix α α ℂ) (C : Matrix α β ℂ)
    (B : Matrix β α ℂ) (D : Matrix β β ℂ) (hD : IsUnit D)
    (hK : IsUnit (Matrix.fromBlocks A C B D)) : IsUnit (A-C*D⁻¹*B) := by
  let := hD.invertible
  simpa only [Matrix.invOf_eq_nonsing_inv] using
    (Matrix.isUnit_fromBlocks_iff_of_invertible₂₂ (A := A) (B := C) (C := B)).mp hK

end ExactFourier.Pivot

end

section
namespace ExactFourier.MatrixPrice





end ExactFourier.MatrixPrice

end

section
namespace ExactFourier
open scoped Kronecker
variable {β : Type} [Fintype β] [DecidableEq β]





namespace MatrixPrice

end MatrixPrice
end ExactFourier

end

section
namespace ExactFourier
open Polynomial
variable {α : Type} [Fintype α] [DecidableEq α]



end ExactFourier

end

section
namespace ExactFourier.Pivot
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]















end ExactFourier.Pivot

end

section
namespace ExactFourier.Pivot
open Polynomial
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]











end ExactFourier.Pivot

namespace ExactFourier.MatrixPrice
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]



end ExactFourier.MatrixPrice

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.PivotJoin
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier.Pivot
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem reverseJoin_eq
    {α : Type} {β : Type} {γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ] (X : Matrix (α⊕β) (α⊕β) ℂ)
    (Y : Matrix (γ⊕β) (γ⊕β) ℂ) :
    reverseJoin X Y=Matrix.fromBlocks
      (Matrix.fromBlocks X.toBlocks₁₁ (X.toBlocks₁₂*Y.toBlocks₂₁) 0 Y.toBlocks₁₁)
      (Matrix.fromRows (X.toBlocks₁₂*Y.toBlocks₂₂) Y.toBlocks₁₂)
      (Matrix.fromCols X.toBlocks₂₁ (X.toBlocks₂₂*Y.toBlocks₂₁))
      (X.toBlocks₂₂*Y.toBlocks₂₂) := by
  ext i j
  rcases i with (i|i)|i <;> rcases j with (j|j)|j <;> rfl

theorem of_join (X : Matrix (α⊕β) (α⊕β) ℂ)
    (Y : Matrix (γ⊕β) (γ⊕β) ℂ)
    (hD : IsUnit X.toBlocks₂₂) (hH : IsUnit Y.toBlocks₂₂) :
    ofMatrix (CellJoin.join X Y)=reverseJoin (ofMatrix X) (ofMatrix Y) := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hD
  have hh := (Matrix.isUnit_iff_isUnit_det _).mp hH
  rw [reverseJoin_eq]
  simp only [ofMatrix,CellJoin.join,matrix,Matrix.toBlocks_fromBlocks₁₁,
    Matrix.toBlocks_fromBlocks₁₂,Matrix.toBlocks_fromBlocks₂₁,Matrix.toBlocks_fromBlocks₂₂,
    Matrix.mul_inv_rev,Matrix.fromRows_mul,Matrix.mul_fromCols]
  have h1 : X.toBlocks₂₂ * X.toBlocks₂₂⁻¹=1 := Matrix.mul_nonsing_inv _ hd
  have h2 : Y.toBlocks₂₂⁻¹ * Y.toBlocks₂₂=1 := Matrix.nonsing_inv_mul _ hh
  have h3 (W : Matrix β α ℂ) : Y.toBlocks₂₂⁻¹*(Y.toBlocks₂₂*W)=W :=
    Matrix.nonsing_inv_mul_cancel_left _ _ hh
  have h4 {τ : Type} (W : Matrix β τ ℂ) : X.toBlocks₂₂*(X.toBlocks₂₂⁻¹*W)=W := by
    rw [← Matrix.mul_assoc,h1,Matrix.one_mul]
  ext i j
  rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
    simp [Matrix.fromBlocks,Matrix.fromRows,Matrix.fromCols,Sum.elim,
      Matrix.sub_apply,Matrix.neg_apply,
      Matrix.mul_assoc,h3,h4,
      Matrix.mul_neg,Matrix.neg_mul]

end ExactFourier.Pivot

end

section
namespace ExactFourier.CellJoin
variable {α γ : Type} [Fintype α] [Fintype γ] [DecidableEq α] [DecidableEq γ]

theorem scalar_price (p : MatrixPrice) (X : Matrix (α⊕PUnit) (α⊕PUnit) ℂ)
    (Y : Matrix (γ⊕PUnit) (γ⊕PUnit) ℂ) (hX : IsUnit X) (hY : IsUnit Y) :
    p.value (join X Y)=p.value X+p.value Y := by
  let e := Equiv.sumComm γ PUnit
  let Y' := Matrix.reindex e e Y
  have hu : IsUnit Y' := TensorTools.unit_reindex e Y hY
  have he : Matrix.reindex (TensorTools.middleEquiv (ι := α) (κ := PUnit) (τ := γ))
      TensorTools.middleEquiv (OnePort.product X Y')=join X Y := by
    rw [OnePort.product,Reindexed.mul,join_eq]
    congr 1
    ext i j
    rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
      simp [OnePort.unionSecond,Y',e,TensorTools.middleEquiv,Matrix.reindex_apply,
        Matrix.fromBlocks,Sum.elim,Matrix.one_apply]
  rw [← he,p.reindex _ _ (OnePort.product_isUnit X Y' hX hu),OnePort.price p X Y' hX hu,
    p.reindex e Y hY]

end ExactFourier.CellJoin

end

section
namespace ExactFourier.Pivot
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem of_unit (K : Matrix (α⊕β) (α⊕β) ℂ)
    (hA : IsUnit K.toBlocks₁₁) (hD : IsUnit K.toBlocks₂₂) : IsUnit (ofMatrix K) :=
  unit _ _ _ _ hA hD

theorem of_reindex_data
    {α : Type} {β : Type} {γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ] (e : α≃γ) (K : Matrix (α⊕β) (α⊕β) ℂ) :
    ofMatrix (Matrix.reindex (Equiv.sumCongr e (Equiv.refl β))
      (Equiv.sumCongr e (Equiv.refl β)) K)=
      Matrix.reindex (Equiv.sumCongr e (Equiv.refl β))
        (Equiv.sumCongr e (Equiv.refl β)) (ofMatrix K) := by
  ext i j
  cases i <;> cases j <;> rfl

theorem run_block_units (K : Matrix (α⊕β) (α⊕β) ℂ)
    (hA : IsUnit K.toBlocks₁₁) (hD : IsUnit K.toBlocks₂₂) (t : ℕ) :
    IsUnit (CellStream.run K t).toBlocks₁₁ ∧ IsUnit (CellStream.run K t).toBlocks₂₂ := by
  induction t with
  | zero =>
    have h1 : (CellStream.run K 0).toBlocks₁₁=1 := by ext i; exact Fin.elim0 i.1
    have h2 : (CellStream.run K 0).toBlocks₂₂=1 := by ext i j; simp [CellStream.run,Matrix.toBlocks₂₂,Matrix.one_apply]
    rw [h1,h2]; exact ⟨isUnit_one,isUnit_one⟩
  | succ t ih =>
    have h1 : (CellStream.run K (t+1)).toBlocks₁₁=
        Matrix.reindex (timeSplit t α).symm (timeSplit t α).symm
          (CellJoin.join K (CellStream.run K t)).toBlocks₁₁ := rfl
    have h2 : (CellStream.run K (t+1)).toBlocks₂₂=
        (CellStream.run K t).toBlocks₂₂*K.toBlocks₂₂ := rfl
    rw [h1,h2]
    exact ⟨TensorTools.unit_reindex _ _ (Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨hA,ih.1⟩),ih.2.mul hD⟩

theorem reverseJoin_scalar_price (p : MatrixPrice) (X : Matrix (α⊕PUnit) (α⊕PUnit) ℂ)
    (Y : Matrix (γ⊕PUnit) (γ⊕PUnit) ℂ) (hX : IsUnit X) (hY : IsUnit Y) :
    p.value (reverseJoin X Y)=p.value X+p.value Y := by
  rw [reverseJoin,p.reindex _ _ (CellJoin.unit Y X hY hX),CellJoin.scalar_price p Y X hY hX,add_comm]

theorem run_scalar_price (p : MatrixPrice) (K : Matrix (α⊕PUnit) (α⊕PUnit) ℂ)
    (hK : IsUnit K) (t : ℕ) : p.value (CellStream.run K t)=(t : ℝ)*p.value K := by
  induction t with
  | zero => simp [CellStream.run,p.one]
  | succ t ih =>
    rw [CellStream.run,p.reindex _ _ (CellJoin.unit K _ hK (CellStream.unit K hK t)),
      CellJoin.scalar_price p K _ hK (CellStream.unit K hK t),ih]
    push_cast; ring

theorem run_pivot_price (p : MatrixPrice) (K : Matrix (α⊕PUnit) (α⊕PUnit) ℂ)
    (hA : IsUnit K.toBlocks₁₁) (hD : IsUnit K.toBlocks₂₂) (t : ℕ) :
    p.value (ofMatrix (CellStream.run K t))=(t : ℝ)*p.value (ofMatrix K) := by
  induction t with
  | zero => simp [CellStream.run,p.one]
  | succ t ih =>
    have hb := run_block_units K hA hD t
    have hJ : IsUnit (ofMatrix (CellJoin.join K (CellStream.run K t))) :=
      of_unit _ (Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨hA,hb.1⟩) (hb.2.mul hD)
    rw [CellStream.run,of_reindex_data,p.reindex _ _ hJ,of_join K _ hD hb.2,
      reverseJoin_scalar_price p _ _ (of_unit K hA hD) (of_unit _ hb.1 hb.2),ih]
    push_cast; ring

end ExactFourier.Pivot

namespace ExactFourier.MatrixPrice
variable {α : Type} [Fintype α] [DecidableEq α]

theorem scalar_pivot_le (p : MatrixPrice) (A : Matrix α α ℂ)
    (C : Matrix α PUnit ℂ) (B : Matrix PUnit α ℂ) (D : Matrix PUnit PUnit ℂ)
    (hA : IsUnit A) (hD : IsUnit D) (hK : IsUnit (Matrix.fromBlocks A C B D)) :
    p.value (Pivot.matrix A C B D)≤p.value (Matrix.fromBlocks A C B D) := by
  let K := Matrix.fromBlocks A C B D
  have h (t : ℕ) : (t : ℝ)*(p.value (Pivot.matrix A C B D)-p.value K)≤4 := by
    have hb := Pivot.run_block_units K hA hD t
    have H := p.pivot_bound (CellStream.run K t).toBlocks₁₁
      (CellStream.run K t).toBlocks₁₂ (CellStream.run K t).toBlocks₂₁
      (CellStream.run K t).toBlocks₂₂ hb.1 hb.2
      (by rw [Matrix.fromBlocks_toBlocks]; exact CellStream.unit K hK t)
    rw [Matrix.fromBlocks_toBlocks] at H
    change p.value (Pivot.ofMatrix (CellStream.run K t)) ≤ _ at H
    rw [Pivot.run_pivot_price p K hA hD t,Pivot.run_scalar_price p K hK t] at H
    simp only [Fintype.card_punit,Nat.cast_one,mul_one] at H
    change (t:ℝ)*p.value (Pivot.matrix A C B D)≤(t:ℝ)*p.value K+4 at H
    linarith
  by_contra hh
  have hd : 0<p.value (Pivot.matrix A C B D)-p.value K := sub_pos.mpr (lt_of_not_ge hh)
  obtain ⟨t,ht⟩ := exists_nat_gt (4/(p.value (Pivot.matrix A C B D)-p.value K))
  have ht' := (div_lt_iff₀ hd).mp ht
  linarith [h t]

/-- Exact scalar pivot invariance, 07-pivots:175--240. The proof uses finite
single-port chains; its constant four is amortized without any continuity law. -/
theorem scalar_pivot_oai (p : MatrixPrice) (A : Matrix α α ℂ)
    (C : Matrix α PUnit ℂ) (B : Matrix PUnit α ℂ) (D : Matrix PUnit PUnit ℂ)
    (hA : IsUnit A) (hD : IsUnit D) (hK : IsUnit (Matrix.fromBlocks A C B D)) :
    p.value (Pivot.matrix A C B D)=p.value (Matrix.fromBlocks A C B D) := by
  apply le_antisymm (p.scalar_pivot_le A C B D hA hD hK)
  have hh := p.scalar_pivot_le (A-C*D⁻¹*B) (C*D⁻¹) (-D⁻¹*B) D⁻¹
    (Pivot.schur_unit A C B D hD hK) (Matrix.isUnit_nonsing_inv_iff.mpr hD)
    (Pivot.unit A C B D hA hD)
  rwa [Pivot.involutive A C B D hD] at hh

end ExactFourier.MatrixPrice

end

end OAI
end

theorem OAI.ExactFourier.MatrixPrice.scalar_pivot : type_of% @OAI.ExactFourier.MatrixPrice.scalar_pivot_oai := @OAI.ExactFourier.MatrixPrice.scalar_pivot_oai

end

section -- aafda623-ebfc-4519-ab2f-e7b172d776d9


section
-- module Solutions.OAIQW_ExactFourier.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. -/
section OAICompat434


end OAICompat434

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.Shears
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier











end ExactFourier

namespace ExactFourier







end ExactFourier

namespace ExactFourier











end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.Prices
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier













end ExactFourier

namespace ExactFourier





end ExactFourier

namespace ExactFourier









end ExactFourier

namespace ExactFourier
open scoped Kronecker

namespace MatrixPrice













end MatrixPrice
end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.PortMatrices
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

universe fourierU1 fourierU2

section
namespace ExactFourier
open scoped Kronecker

namespace Reindexed

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]



end Reindexed

end ExactFourier

namespace ExactFourier







end ExactFourier

namespace ExactFourier



















end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.LinearDAG
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier







end ExactFourier

namespace ExactFourier



end ExactFourier

namespace ExactFourier





end ExactFourier

namespace ExactFourier



end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.TensorTools
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/-! Exact finite tensor and disjoint-block constructions for the triangular
monotonicity experiment in 05-corners:130–201. -/
namespace ExactFourier
open scoped Kronecker BigOperators
namespace TensorTools

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

 

 

 



end TensorTools
end ExactFourier

end

section
/-! Two cell programs sharing only their persistent state space. Unlike the
triangular experiment, no invertibility of the state block is assumed. -/
namespace ExactFourier
open TensorTools
namespace CellJoin
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]







end CellJoin
end ExactFourier

end

section
namespace ExactFourier.Triangular
open scoped Kronecker BigOperators
open TensorTools

variable {α β σ κ : Type} [Fintype α] [Fintype β] [Fintype σ] [Fintype κ]
  [DecidableEq α] [DecidableEq β] [DecidableEq σ] [DecidableEq κ]

 

 

 

 

end ExactFourier.Triangular

end

section
/-! Whole-row-block compression used in the proof of triangular monotonicity
(05-corners.tex:145–209). Only the block-copy index is changed; individual rows
of a spatial block are never independently mixed. -/
namespace ExactFourier.RowCompression
open scoped BigOperators

section Splitting
variable {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F]





end Splitting
section Matrices
variable {K α β : Type*} [Field K] [Fintype α] [DecidableEq α]





end Matrices
end ExactFourier.RowCompression

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.SparseShear
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/-! Sparse whole-block cancellations in triangular monotonicity. -/
namespace ExactFourier
open scoped BigOperators

namespace MatrixPrice
variable (p : MatrixPrice)
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]









end MatrixPrice
end ExactFourier

end

section
/-! Normalized whole-row-block tensor recursion and its sparse generators.
The change of basis acts only on the call index, as in corner:eq:actual-row-block. -/
namespace ExactFourier.Triangular
open scoped Kronecker BigOperators
open TensorTools
variable {α β σ κ : Type} [Fintype α] [Fintype β] [Fintype σ] [Fintype κ]
  [DecidableEq α] [DecidableEq β] [DecidableEq σ] [DecidableEq κ]















end ExactFourier.Triangular

end

section
namespace ExactFourier.Triangular
open scoped Kronecker BigOperators
open TensorTools

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]













end ExactFourier.Triangular

end

section
namespace ExactFourier.Triangular
open scoped Kronecker BigOperators
open TensorTools
variable {α σ κ : Type} [Fintype α] [Fintype σ] [Fintype κ]
  [DecidableEq α] [DecidableEq σ] [DecidableEq κ]











end ExactFourier.Triangular

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.Triangular
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/-! Triangular monotonicity, 05-corners:116–209. The arbitrary block-copy basis
change is paid on both sides and cancels exactly, not estimated or assumed free. -/
namespace ExactFourier
open scoped Kronecker BigOperators
open Triangular TensorTools
namespace MatrixPrice
variable (p : MatrixPrice)
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]







end MatrixPrice
end ExactFourier

end

section
/-! Exact coefficient-basis truncation, as used in the time cascade and feedback
proof on the path to the absent finite-win main theorem. Time comes first. -/

namespace ExactFourier.CoefficientTime
open scoped BigOperators Kronecker















end ExactFourier.CoefficientTime

end

section
namespace ExactFourier
open scoped BigOperators
open TensorTools

namespace MatrixPrice
variable (p : MatrixPrice) {α : Type} [Fintype α] [DecidableEq α]





end MatrixPrice
end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.StreamSeries
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/-! The finite-coefficient meaning of the cell transfer H(z). The geometric
resolvent is defined coefficientwise, without assumptions on D. -/
namespace ExactFourier
open scoped BigOperators
namespace CellSeries
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]





end CellSeries
end ExactFourier

end

section
/-! Literal finite cell word, one persistent state carried through t fresh data
blocks. All coordinates are allowed arbitrary initial values. -/
namespace ExactFourier
open TensorTools CoefficientTime
open scoped BigOperators
namespace CellStream
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]





variable (M : Matrix α α ℂ) (C : Matrix α β ℂ) (B : Matrix β α ℂ) (D : Matrix β β ℂ)









end CellStream
end ExactFourier

end

section
/-! Sequential tensor-axis programs share the full data space but have disjoint
persistent state spaces. The ordering of all noncommuting factors is explicit. -/
namespace ExactFourier
open TensorTools
namespace AxisJoin
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]







end AxisJoin
end ExactFourier

end

section
/-! Parallel lifts of a finite stream. Time remains outermost, and no additional
coordinates are inserted. -/
namespace ExactFourier
open CoefficientTime TensorTools
open scoped Kronecker
namespace TimeLifts
variable {σ ρ α β : Type} [Fintype σ] [Fintype ρ] [Fintype α] [Fintype β]
  [DecidableEq σ] [DecidableEq ρ] [DecidableEq α] [DecidableEq β]














end TimeLifts
end ExactFourier

end

section
/-! The same exact tensor index for scalar, polynomial, and series matrices.
The zero tensor power has one coordinate and is identity. -/
namespace ExactFourier
open scoped Kronecker BigOperators
open Triangular TensorTools
namespace TensorAxis

variable {α : Type} [Fintype α] [DecidableEq α]
variable {R S : Type} [CommSemiring R] [CommSemiring S]







end TensorAxis
end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.CascadeWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier
open scoped Kronecker BigOperators
open TensorAxis CoefficientTime TensorTools
namespace Cascade

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]





variable (M : Matrix α α ℂ) (C : Matrix α β ℂ) (B : Matrix β α ℂ) (D : Matrix β β ℂ)







end Cascade
end ExactFourier

end

section
/-! Polynomial clearing for the cascade (05-corners:327–369). No inverse of D
and no genericity of evaluation points is used. -/
namespace ExactFourier
namespace CellPoly
open Polynomial
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]




















end CellPoly
end ExactFourier

end

section
namespace ExactFourier
open scoped Kronecker
open TensorAxis
namespace Cascade
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable {R : Type} [CommSemiring R]









end Cascade
end ExactFourier

end

section
namespace ExactFourier
open scoped BigOperators Kronecker
namespace PolynomialMatrix
variable {ι κ τ υ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype υ]











end PolynomialMatrix
namespace Cascade
open PolynomialMatrix TensorAxis
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]





end Cascade
end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.CircuitExtensions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier









end ExactFourier

end

section
/-! Finite-index wrappers for the exact charged DAG model. These are used for the
state-clearing tensor-axis maps in the cascade and coefficient boundary cost. -/
namespace ExactFourier
open scoped BigOperators Kronecker

namespace TypedDAG
variable {ι κ τ υ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype υ]


























end TypedDAG
end ExactFourier

end

section
/-! Charged scalar DAGs for the tensor-axis local maps used in the cascade. -/
namespace ExactFourier
open scoped Kronecker
namespace TypedDAG
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]





variable {α : Type} [Fintype α] [DecidableEq α]





end TypedDAG
end ExactFourier

end

section
/-! Exact charged reconstruction of coefficient vectors from finitely many
scalar evaluations. All interpolation constants are prechosen and charged;
no pole avoidance or analytic limit is used. -/
namespace ExactFourier
open scoped BigOperators
namespace PolynomialDAG
variable {ι κ : Type} [Fintype ι] [Fintype κ]













end PolynomialDAG
end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.ClearedCircuit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/-! The O_K(k² n^k) evaluation DAG and O_K((k+1)³ n^k) coefficient
DAG for the literal polynomial state correction, uniform in truncation length. -/
namespace ExactFourier
open scoped Kronecker
open TensorAxis TypedDAG PolynomialDAG
namespace Cascade
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]







end Cascade
end ExactFourier

end

section
/-! Exact finite elimination of initial-state contamination. No corner principle
is used: only the already proved triangular monotonicity and dirty shear replay. -/
namespace ExactFourier
open scoped Kronecker BigOperators

namespace TypedDAG
variable {ι κ : Type} [Fintype ι] [Fintype κ]




end TypedDAG

namespace MatrixPrice
variable (p : MatrixPrice) {α β : Type} [Fintype α] [Fintype β]
  [DecidableEq α] [DecidableEq β]



end MatrixPrice
end ExactFourier

end

section
/-! Radix-two algebra used by the scalar-convolution bound in the missing main
proof. This is the ordinary O(n log n) support algorithm, NOT a main saving. -/
namespace ExactFourier.RadixTwo
open scoped BigOperators
open Polynomial























end ExactFourier.RadixTwo

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.FFTCircuit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/-! The exact radix-two DAG needed by scalar convolution in the missing main proof.
All multiplies by the roots and normalization scalars are charged. -/
namespace ExactFourier.RadixTwo
open scoped BigOperators



end ExactFourier.RadixTwo

end

section
/-! The uniform scalar-convolution main dependency. All operations are charged;
truncated series and constants may vary with the requested length. -/
namespace ExactFourier.ScalarConvolution
open Polynomial CoefficientTime RadixTwo
open scoped BigOperators

















end ExactFourier.ScalarConvolution

end

section
/-! Unsigned scalar preprocessing and exact elimination of the cleared
initial-state response, using triangular monotonicity only. -/
namespace ExactFourier
open scoped Kronecker
open CoefficientTime TensorTools
namespace CoefficientTime
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]





end CoefficientTime
namespace MatrixPrice
variable (p : MatrixPrice) {α β : Type} [Fintype α] [Fintype β]
  [DecidableEq α] [DecidableEq β]



end MatrixPrice
end ExactFourier

end

section
namespace ExactFourier
open scoped Kronecker
open TensorAxis CoefficientTime PolynomialDAG
namespace Cascade
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]







end Cascade
end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.Boundary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier.Boundary
open Polynomial
open scoped BigOperators





















end ExactFourier.Boundary

end

section
/-! Literal relation between modulus multiplication and the supported correction.
This is the missing interface at 06-feedback:86--196, not an assumed theorem.
Noncommutative coefficient matrices remain ordered J_i G_j. -/
namespace ExactFourier.Boundary
open Polynomial
open CoefficientTime
open scoped Kronecker BigOperators











end ExactFourier.Boundary

namespace ExactFourier.Boundary
open Polynomial CoefficientTime
open scoped Kronecker BigOperators













end ExactFourier.Boundary

namespace ExactFourier.Boundary
open Polynomial CoefficientTime
open scoped Kronecker BigOperators



end ExactFourier.Boundary

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.CascadeLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/-! The real limit used by the cascade-to-corner argument. Only the fixed real
prices are compared; no continuity of a price functional is used. -/
namespace ExactFourier
open Filter Topology





end ExactFourier

end

section
/-! Invertible corners in block form, obtained from the exact uniform cascade,
not by deleting paid coordinates or assuming price continuity. -/
namespace ExactFourier
open TensorAxis CoefficientTime
namespace MatrixPrice
variable (p : MatrixPrice)
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]



end MatrixPrice
end ExactFourier

end

section
/-! Literal arbitrary invertible square submatrix theorem, and its one-way DAG
corollary. Independent permutations use only the standing monomial law. -/
namespace ExactFourier
namespace MatrixPrice
variable (p : MatrixPrice)
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]



end MatrixPrice

namespace MatrixPrice
variable (p : MatrixPrice)
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]





end MatrixPrice

namespace TypedDAG
variable {ι : Type} [Fintype ι] [DecidableEq ι]

end TypedDAG
end ExactFourier

end

section
/-! Charged common-generator circuits for the active coefficient boundary.
Generator outputs are shared across output times; every scalar weight is charged. -/
namespace ExactFourier
open scoped BigOperators
namespace TypedDAG
variable {α β γ ι : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype ι]







end TypedDAG
end ExactFourier

end

section
/-! Uniform O((k+1)^2 n^k) DAGs for each tensor coefficient, with no
invertibility assumptions at interpolation nodes. -/
namespace ExactFourier
open TensorAxis PolynomialDAG PolynomialMatrix
namespace Boundary
variable {α : Type} [Fintype α] [DecidableEq α]



end Boundary
end ExactFourier

end

section
/-! The exact disjoint active set and its direct-summand price. -/
namespace ExactFourier.Boundary
open scoped BigOperators



variable {ι : Type} [Fintype ι] [DecidableEq ι]





end ExactFourier.Boundary

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.BoundaryActiveCircuit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/-! Common ordered spatial generators for the active boundary DAG. Scalar
weights may be arbitrarily large and depend on the modulus; every use is charged. -/
namespace ExactFourier.Boundary
open scoped BigOperators
open TensorAxis PolynomialMatrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]





end ExactFourier.Boundary

end

section
/-! Uniform sixth-degree active correction bound. No inverse evaluation circuit
and no bound on scalar interpolation weights is used. -/
namespace ExactFourier.Boundary
open TensorAxis PolynomialMatrix
variable {α : Type} [Fintype α] [DecidableEq α]





end ExactFourier.Boundary

end

section
/-! Uniform scalar-prefix price; the untouched suffix is restored literally. -/
namespace ExactFourier.ScalarConvolution
open CoefficientTime







end ExactFourier.ScalarConvolution

end

section
namespace ExactFourier.MatrixPrice
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]











end ExactFourier.MatrixPrice

end

section
/-! Uniform coefficient-boundary comparison, 06-feedback:20--46. All modulus
coefficients are literal charged constants. The estimate even holds at short
lengths; its intended use is t>k*deg G. -/
namespace ExactFourier.Boundary
open PolynomialMatrix TensorAxis CoefficientTime
open scoped Kronecker
variable {α : Type} [Fintype α] [DecidableEq α]



end ExactFourier.Boundary

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.PolynomialClearing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier
open TensorAxis CoefficientTime
open scoped Kronecker
namespace Boundary
variable {α : Type} [Fintype α] [DecidableEq α]





end Boundary
end ExactFourier

end

section
/-! Exact finite Taylor change of coefficient basis. -/
namespace ExactFourier.Taylor
open Polynomial
open scoped BigOperators Kronecker











variable {α : Type} [Fintype α] [DecidableEq α]



end ExactFourier.Taylor

end

section
namespace ExactFourier.Taylor
open Polynomial CoefficientTime
open scoped Kronecker





variable {α : Type} [Fintype α] [DecidableEq α]







end ExactFourier.Taylor

end

section
namespace ExactFourier.CellPoly
open Polynomial
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]











end ExactFourier.CellPoly

end

section
/-! The real limit used by the boundary comparison argument. Only the fixed real
prices are compared; no continuity of a price functional is used. -/
namespace ExactFourier
open Filter Topology





end ExactFourier

end

section
/-! The literal feedback law; the state block D is not assumed invertible.
The limiting inequalities compare fixed matrix prices, never their continuity. -/
namespace ExactFourier.MatrixPrice
open TensorAxis CoefficientTime Polynomial
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]



end ExactFourier.MatrixPrice

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.PivotAlgebra
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier.Pivot
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]



end ExactFourier.Pivot

end

section
namespace ExactFourier
open scoped Kronecker
variable {β : Type} [Fintype β] [DecidableEq β]





end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.PivotJoin
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier
namespace BasisExchange
variable {α : Type} [Fintype α] [DecidableEq α]

theorem mix_mul
    {α : Type} [Fintype α] [DecidableEq α] (U V W : Matrix (α⊕PUnit) (α⊕PUnit) ℂ) :
    mix U V*W=mix (U*W) (V*W) := by
  ext i j
  cases i <;> cases j <;>
    simp [mix,Matrix.fromBlocks,Matrix.toBlocks₁₁,Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₁,Matrix.toBlocks₂₂,Matrix.mul_apply,Fintype.sum_sum_type,Sum.elim]

theorem mix_one_left
    {α : Type} [Fintype α] [DecidableEq α] (T : Matrix (α⊕PUnit) (α⊕PUnit) ℂ) :
    mix 1 T=Matrix.fromBlocks 1 0 T.toBlocks₂₁ T.toBlocks₂₂ := by
  ext i j; cases i <;> cases j <;> simp [mix,Matrix.fromBlocks,Matrix.toBlocks₁₁,
    Matrix.toBlocks₁₂,Matrix.toBlocks₂₁,Matrix.toBlocks₂₂,Matrix.one_apply]

theorem mix_one_right
    {α : Type} [Fintype α] [DecidableEq α] (T : Matrix (α⊕PUnit) (α⊕PUnit) ℂ) :
    mix T 1=Matrix.fromBlocks T.toBlocks₁₁ T.toBlocks₁₂ 0 1 := by
  ext i j; cases i <;> cases j <;> simp [mix,Matrix.fromBlocks,Matrix.toBlocks₁₁,
    Matrix.toBlocks₁₂,Matrix.toBlocks₂₁,Matrix.toBlocks₂₂]

theorem price_split (p : MatrixPrice) (U V : Matrix (α⊕PUnit) (α⊕PUnit) ℂ)
    (hU : IsUnit U) (hV : IsUnit V) (hU' : IsUnit (mix U V)) (hV' : IsUnit (mix V U)) :
    p.value (mix V U*(mix U V)⁻¹)=p.value (V*U⁻¹) := by
  let T := V*U⁻¹
  have hi := Matrix.isUnit_nonsing_inv_iff.mpr hU
  have hT : IsUnit T := hV.mul hi
  have hUinv := Matrix.mul_nonsing_inv U ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  have hrel : T*U=V := Matrix.nonsing_inv_mul_cancel_right _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  have hL : mix U V*U⁻¹=mix 1 T := by rw [mix_mul,hUinv]
  have hR : mix V U*U⁻¹=mix T 1 := by rw [mix_mul,hUinv]
  have huL : IsUnit (mix 1 T) := by rw [← hL]; exact hU'.mul hi
  have huR : IsUnit (mix T 1) := by rw [← hR]; exact hV'.mul hi
  rw [mix_one_left] at huL
  rw [mix_one_right] at huR
  have hD := (Matrix.isUnit_fromBlocks_zero₁₂.mp huL).2
  have hA := (Matrix.isUnit_fromBlocks_zero₂₁.mp huR).1
  have hP : Pivot.ofMatrix T*(mix U V)=mix V U := by
    have hl : mix U V=mix 1 T*U := by rw [mix_mul,Matrix.one_mul,hrel]
    have hr : mix V U=mix T 1*U := by rw [mix_mul,Matrix.one_mul,hrel]
    rw [hl,hr,← Matrix.mul_assoc,mix_one_left,mix_one_right]
    rw [Pivot.ofMatrix,Pivot.solve _ _ _ _ hD]
  have he : mix V U*(mix U V)⁻¹=Pivot.ofMatrix T := by
    rw [← hP,Matrix.mul_nonsing_inv_cancel_right _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hU')]
  rw [he]
  exact p.scalar_pivot T.toBlocks₁₁ T.toBlocks₁₂ T.toBlocks₂₁ T.toBlocks₂₂ hA hD
    (by rwa [Matrix.fromBlocks_toBlocks]) |>.trans (by rw [Matrix.fromBlocks_toBlocks])

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem update_isolate
    {ι : Type} [Fintype ι] [DecidableEq ι] (U V : Matrix ι ι ℂ) (i : ι) :
    Matrix.reindex (isolate i) (isolate i) (U.updateRow i (V i))=
      mix (Matrix.reindex (isolate i) (isolate i) U) (Matrix.reindex (isolate i) (isolate i) V) := by
  ext a b
  rcases a with ⟨a,ha⟩|⟨⟩ <;> rcases b with ⟨b,hb⟩|⟨⟩ <;>
    simp_all [Matrix.reindex_apply,isolate,mix,Matrix.fromBlocks,Matrix.toBlocks₁₁,
      Matrix.toBlocks₁₂,Matrix.toBlocks₂₁,Matrix.toBlocks₂₂,Matrix.updateRow_apply]

/-- Exchange any corresponding members of two bases, assuming exactly that
both original and both exchanged lists are bases. -/
theorem price (p : MatrixPrice) (U V : Matrix ι ι ℂ) (i : ι)
    (hU : IsUnit U) (hV : IsUnit V)
    (hU' : IsUnit (U.updateRow i (V i))) (hV' : IsUnit (V.updateRow i (U i))) :
    p.value (V.updateRow i (U i)*(U.updateRow i (V i))⁻¹)=p.value (V*U⁻¹) := by
  let e := isolate i
  have h := price_split p (Matrix.reindex e e U) (Matrix.reindex e e V)
    (TensorTools.unit_reindex _ _ hU) (TensorTools.unit_reindex _ _ hV)
    (by rw [← update_isolate]; exact TensorTools.unit_reindex _ _ hU')
    (by rw [← update_isolate]; exact TensorTools.unit_reindex _ _ hV')
  rw [← update_isolate,← update_isolate,Matrix.inv_reindex,← Reindexed.mul,
    Matrix.inv_reindex,← Reindexed.mul] at h
  rw [p.reindex _ _ (hV'.mul (Matrix.isUnit_nonsing_inv_iff.mpr hU')),
    p.reindex _ _ (hV.mul (Matrix.isUnit_nonsing_inv_iff.mpr hU))] at h
  exact h

end BasisExchange
end ExactFourier

end

section
namespace ExactFourier.DensePair
open scoped Matrix

theorem J_monomial (l : ℂ) (hl : l≠0) : MonomialMatrix (J l) := by
  refine ⟨cycle,![l,1,1,1],?_,?_⟩
  · intro i; fin_cases i <;> simp [hl]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [J,cycle]

theorem X_eq (l : ℂ) : X l=1+J l := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [X,J]

theorem det_J (l : ℂ) : (J l).det=-l := by
  rw [Matrix.det_succ_row_zero]
  norm_num [J,Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,
    show (2 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) < 2 by decide, show ¬(2 : Fin 3) ≤ 1 by decide,
    show (1 : Fin 4) < 2 by decide, show ¬(2 : Fin 4) ≤ 1 by decide]

theorem det_X (l : ℂ) : (X l).det=1-l := by
  rw [Matrix.det_succ_row_zero]
  norm_num [X,Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,
    show (2 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) < 2 by decide, show ¬(2 : Fin 3) ≤ 1 by decide,
    show (1 : Fin 4) < 2 by decide, show ¬(2 : Fin 4) ≤ 1 by decide] ; ring

theorem det_Xb (l : ℂ) : (Xb l).det=1 := by
  rw [Matrix.det_succ_row_zero]
  norm_num [Xb,Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,
    show (2 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) < 2 by decide, show ¬(2 : Fin 3) ≤ 1 by decide,
    show (1 : Fin 4) < 2 by decide, show ¬(2 : Fin 4) ≤ 1 by decide]

theorem det_Xd : Xd.det=1 := by
  rw [Matrix.det_succ_row_zero]
  norm_num [Xd,Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,
    show (2 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) < 2 by decide, show ¬(2 : Fin 3) ≤ 1 by decide,
    show (1 : Fin 4) < 2 by decide, show ¬(2 : Fin 4) ≤ 1 by decide]

theorem det_Y1 : Y1.det=1 := by
  rw [Matrix.det_succ_row_zero]
  norm_num [Y1,Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,
    show (2 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) < 2 by decide, show ¬(2 : Fin 3) ≤ 1 by decide,
    show (1 : Fin 4) < 2 by decide, show ¬(2 : Fin 4) ≤ 1 by decide]

theorem det_Y2 : Y2.det=1 := by
  rw [Matrix.det_succ_row_zero]
  norm_num [Y2,Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,
    show (2 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) < 2 by decide, show ¬(2 : Fin 3) ≤ 1 by decide,
    show (1 : Fin 4) < 2 by decide, show ¬(2 : Fin 4) ≤ 1 by decide]

theorem det_Y3 : Y3.det=1 := by
  rw [Matrix.det_succ_row_zero]
  norm_num [Y3,Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,
    show (2 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) < 2 by decide, show ¬(2 : Fin 3) ≤ 1 by decide,
    show (1 : Fin 4) < 2 by decide, show ¬(2 : Fin 4) ≤ 1 by decide]

theorem det_Y4 (l : ℂ) : (Y4 l).det=1 := by
  rw [Matrix.det_succ_row_zero]
  norm_num [Y4,Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,
    show (2 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) < 2 by decide, show ¬(2 : Fin 3) ≤ 1 by decide,
    show (1 : Fin 4) < 2 by decide, show ¬(2 : Fin 4) ≤ 1 by decide]

theorem det_Y5 (l : ℂ) : (Y5 l).det=1 := by
  rw [Matrix.det_succ_row_zero]
  norm_num [Y5,Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,
    show (2 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) < 2 by decide, show ¬(2 : Fin 3) ≤ 1 by decide,
    show (1 : Fin 4) < 2 by decide, show ¬(2 : Fin 4) ≤ 1 by decide]

theorem det_Y6 (l : ℂ) : (Y6 l).det=1-l := by
  rw [Matrix.det_succ_row_zero]
  norm_num [Y6,Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,
    show (2 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) < 2 by decide, show ¬(2 : Fin 3) ≤ 1 by decide,
    show (1 : Fin 4) < 2 by decide, show ¬(2 : Fin 4) ≤ 1 by decide] ; ring

theorem exchange01 (l : ℂ) :
    (1 : Matrix (Fin 4) (Fin 4) ℂ).updateRow 1 (X l 1)=Y1 ∧
      (X l).updateRow 1 ((1 : Matrix (Fin 4) (Fin 4) ℂ) 1)=Xb l := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Y1,X,Xb,Matrix.updateRow_apply]

theorem exchange23 (l : ℂ) : Y2.updateRow 1 (Xb l 1)=Y3 ∧
    (Xb l).updateRow 1 (Y2 1)=X l := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Y2,Y3,X,Xb,Matrix.updateRow_apply]

theorem exchange34 (l : ℂ) : Y3.updateRow 3 (X l 3)=Y4 l ∧
    (X l).updateRow 3 (Y3 3)=Xd := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Y3,Y4,X,Xd,Matrix.updateRow_apply]

theorem exchange56 (l : ℂ) : (Y5 l).updateRow 3 (Xd 3)=Y6 l ∧
    Xd.updateRow 3 (Y5 l 3)=X l := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Y5,Y6,X,Xd,Matrix.updateRow_apply]

theorem shear12 : Y2=Matrix.transvection 0 1 1*Y1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Y1,Y2,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.transvection,Matrix.single,Matrix.one_apply]

theorem shear45 (l : ℂ) : Y5 l=Matrix.transvection 2 3 1*Y4 l := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Y4,Y5,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.transvection,Matrix.single,Matrix.one_apply]

end ExactFourier.DensePair

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.MonomialFeedback
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier.MatrixPrice
open scoped Matrix Kronecker
variable {α : Type} [Fintype α] [DecidableEq α]

theorem one_add_monomial (p : MatrixPrice) (J : Matrix α α ℂ)
    (hJ : IsUnit J) (hmono : MonomialMatrix J) (hI : IsUnit (1+J)) :
    p.value (1+J)≤Fintype.card α := by
  let F : Matrix (Fin 2) (Fin 2) ℂ := !![1,1;1,0]
  have hF : IsUnit F := by
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    norm_num [F,Matrix.det_fin_two]
  have hpF : p.value F=1 := by
    have he : F=(Matrix.transvection (1 : Fin 2) 0 (1 : ℂ)).submatrix
        (Equiv.swap 0 1) (Equiv.refl _) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [F,Matrix.transvection,Matrix.single,Matrix.submatrix_apply]
    rw [he,p.submatrix_equiv _ (transvection_isUnit _ _ (by decide) _) _,p.normalized]
  have hT : IsUnit (pairLayer (β := α) F) := pairLayer_unit F hF
  have hP : IsUnit (Matrix.fromBlocks (1 : Matrix α α ℂ) 0 0 J) :=
    Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one,hJ⟩
  have he : pairLayer (β := α) F*Matrix.fromBlocks (1 : Matrix α α ℂ) 0 0 J=
      Matrix.fromBlocks 1 J 1 0 := by
    rw [pairLayer_eq]
    simp [F,Matrix.fromBlocks_multiply]
  have hK : IsUnit (Matrix.fromBlocks (1 : Matrix α α ℂ) J (1 : Matrix α α ℂ) 0) := by
    rw [← he]; exact hT.mul hP
  have hpT : p.value (pairLayer (β := α) F)=Fintype.card α := by
    rw [pairLayer,p.reindex _ _ (TensorTools.unit_tensor _ _ hF isUnit_one),
      p.tensor _ _ hF isUnit_one,hpF,p.one]
    ring
  have hpP : p.value (Matrix.fromBlocks (1 : Matrix α α ℂ) 0 0 J)=0 := by
    rw [p.directSum _ _ isUnit_one hJ,p.one,(p.zero_iff J hJ).mpr hmono,zero_add]
  have hp := p.mul_le _ _ hT hP
  rw [he,hpT,hpP,add_zero] at hp
  have hf := p.feedback (1 : Matrix α α ℂ) J 1 0 1 isUnit_one hK
    (by simp) (by simpa [CellPoly.feedback] using hI)
  simpa [CellPoly.feedback] using hf.trans hp

theorem source_shear (p : MatrixPrice) (U V : Matrix α α ℂ) (hU : IsUnit U) (hV : IsUnit V)
    (i j : α) (hij : i≠j) (c : ℂ) :
    p.value (V*(Matrix.transvection i j c*U)⁻¹)≤p.value (V*U⁻¹)+1 := by
  have hE := transvection_isUnit i j hij c
  rw [Matrix.mul_inv_rev,← Matrix.mul_assoc]
  have hh := p.mul_le (V*U⁻¹) (Matrix.transvection i j c)⁻¹
    (hV.mul (Matrix.isUnit_nonsing_inv_iff.mpr hU)) (Matrix.isUnit_nonsing_inv_iff.mpr hE)
  rw [p.inverse _ hE] at hh
  have hhE := p.transvection_le_one i j hij c
  linarith

end ExactFourier.MatrixPrice

end

section
namespace ExactFourier.DensePair
open scoped Matrix

theorem four_price (p : MatrixPrice) (l : ℂ) (hl : l≠0) (hl1 : l≠1) :
    p.value (X l*(Y6 l)⁻¹)≤6 := by
  have hneq : 1-l≠0 := sub_ne_zero.mpr (Ne.symm hl1)
  have hX : IsUnit (X l) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by rwa [det_X]))
  have hJ : IsUnit (J l) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by simpa [det_J] using hl))
  have hXb : IsUnit (Xb l) := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [det_Xb]; exact isUnit_one)
  have hXd : IsUnit Xd := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [det_Xd]; exact isUnit_one)
  have hY1 : IsUnit Y1 := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [det_Y1]; exact isUnit_one)
  have hY2 : IsUnit Y2 := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [det_Y2]; exact isUnit_one)
  have hY3 : IsUnit Y3 := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [det_Y3]; exact isUnit_one)
  have hY4 : IsUnit (Y4 l) := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [det_Y4]; exact isUnit_one)
  have hY5 : IsUnit (Y5 l) := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [det_Y5]; exact isUnit_one)
  have hY6 : IsUnit (Y6 l) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by rwa [det_Y6]))
  have h0 := p.one_add_monomial (J l) hJ (J_monomial l hl) (by rwa [← X_eq])
  rw [← X_eq] at h0
  have h01 := BasisExchange.price p 1 (X l) 1 isUnit_one hX
    (by rw [(exchange01 l).1]; exact hY1) (by rw [(exchange01 l).2]; exact hXb)
  rw [(exchange01 l).1,(exchange01 l).2,inv_one,mul_one] at h01
  have h12 := p.source_shear Y1 (Xb l) hY1 hXb 0 1 (by decide) 1
  rw [← shear12] at h12
  have h23 := BasisExchange.price p Y2 (Xb l) 1 hY2 hXb
    (by rw [(exchange23 l).1]; exact hY3) (by rw [(exchange23 l).2]; exact hX)
  rw [(exchange23 l).1,(exchange23 l).2] at h23
  have h34 := BasisExchange.price p Y3 (X l) 3 hY3 hX
    (by rw [(exchange34 l).1]; exact hY4) (by rw [(exchange34 l).2]; exact hXd)
  rw [(exchange34 l).1,(exchange34 l).2] at h34
  have h45 := p.source_shear (Y4 l) Xd hY4 hXd 2 3 (by decide) 1
  rw [← shear45] at h45
  have h56 := BasisExchange.price p (Y5 l) Xd 3 hY5 hXd
    (by rw [(exchange56 l).1]; exact hY6) (by rw [(exchange56 l).2]; exact hX)
  rw [(exchange56 l).1,(exchange56 l).2] at h56
  norm_num at h0
  linarith

end ExactFourier.DensePair

end

section
noncomputable section
namespace ExactFourier.DensePair
open scoped Matrix Kronecker

theorem rankOne_mul (l : ℂ) (hl1 : l≠1) :
    rankOne l*(Y6 l).submatrix rowY (Equiv.refl _)=
      (X l).submatrix rowX (Equiv.refl _) := by
  have h : 1-l≠0 := sub_ne_zero.mpr (Ne.symm hl1)
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [rankOne,delta,signs,Y6,X,rowY,rowX,Fin.sum_univ_succ,
      Matrix.submatrix_apply,Matrix.one_apply] <;> field_simp <;> ring

theorem left1_ne (l : ℂ) (hl : l≠0) (hl1 : l≠1) : ∀ i,left1 l i≠0 := by
  intro i
  fin_cases i <;> simp [left1,delta,hl,sub_ne_zero.mpr (Ne.symm hl1)]

theorem signs_ne : ∀ i,signs i≠0 := by intro i; fin_cases i <;> norm_num [signs]

theorem scale1 (l : ℂ) (hl : l≠0) (hl1 : l≠1) :
    Matrix.diagonal (left1 l)*rankOne l*Matrix.diagonal signs=scaled l := by
  have h : 1-l≠0 := sub_ne_zero.mpr (Ne.symm hl1)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal_mul,Matrix.mul_diagonal,rankOne,left1,delta,signs,scaled
      ] <;> field_simp <;> ring

theorem left2_ne (l : ℂ) (hl : l≠0) : ∀ i,left2 l i≠0 := by
  intro i; fin_cases i <;> simp [left2,hl]
theorem right2_ne (l : ℂ) (hl : l≠0) : ∀ i,right2 l i≠0 := by
  intro i; fin_cases i <;> simp [right2,hl]

theorem scale2 (l : ℂ) (hl : l≠0) :
    Matrix.diagonal (left2 l)*scaled l*Matrix.diagonal (right2 l)=scaled2 l⁻¹ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal_mul,Matrix.mul_diagonal,left2,right2,scaled,scaled2,hl,pow_two]

theorem tensor_scaled (u : ℂ) : (B u⊗ₖB u).submatrix bitsRow bitsCol=scaled2 u := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [B,bitsRow,bitsCol,scaled2,Matrix.submatrix_apply,pow_two]

theorem B_unit (u : ℂ) (hu : u≠1) : IsUnit (B u) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [isUnit_iff_ne_zero]
  simpa [B,Matrix.det_fin_two] using sub_ne_zero.mpr hu

end ExactFourier.DensePair

end
end

section
namespace ExactFourier.DensePair
open scoped Matrix Kronecker

theorem rankOne_price (p : MatrixPrice) (l : ℂ) (hl : l≠0) (hl1 : l≠1) :
    IsUnit (rankOne l) ∧ p.value (rankOne l)≤6 := by
  have hX : IsUnit (X l) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (by rw [det_X]; exact sub_ne_zero.mpr (Ne.symm hl1)))
  have hY : IsUnit (Y6 l) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (by rw [det_Y6]; exact sub_ne_zero.mpr (Ne.symm hl1)))
  have hY' := (Matrix.isUnit_submatrix_equiv rowY (Equiv.refl _)).mpr hY
  have he : rankOne l=(X l).submatrix rowX (Equiv.refl _)*
      ((Y6 l).submatrix rowY (Equiv.refl _))⁻¹ := by
    rw [← rankOne_mul l hl1,Matrix.mul_nonsing_inv_cancel_right _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hY')]
  have hf : rankOne l=(X l*(Y6 l)⁻¹).submatrix rowX rowY := by
    rw [he,Matrix.inv_submatrix_equiv,Matrix.submatrix_mul_equiv]
  rw [hf]
  exact ⟨(Matrix.isUnit_submatrix_equiv rowX rowY).mpr
    (hX.mul (Matrix.isUnit_nonsing_inv_iff.mpr hY)),
    by rw [p.submatrix_equiv _ (hX.mul (Matrix.isUnit_nonsing_inv_iff.mpr hY))];
       exact four_price p l hl hl1⟩

theorem normalized_price (p : MatrixPrice) (u : ℂ) (hu : u≠0) (hu1 : u≠1) :
    p.value (B u)≤(3:ℝ)/2 := by
  let l := u⁻¹
  have hl : l≠0 := inv_ne_zero hu
  have hl1 : l≠1 := by simpa [l] using hu1
  obtain ⟨hT,hprice⟩ := rankOne_price p l hl hl1
  have hD1 : IsUnit (Matrix.diagonal (left1 l)) := Matrix.isUnit_diagonal.mpr
    (Pi.isUnit_iff.mpr (fun i => isUnit_iff_ne_zero.mpr (left1_ne l hl hl1 i)))
  have hR1 : IsUnit (Matrix.diagonal signs) := Matrix.isUnit_diagonal.mpr
    (Pi.isUnit_iff.mpr (fun i => isUnit_iff_ne_zero.mpr (signs_ne i)))
  have hS : IsUnit (scaled l) := by rw [← scale1 l hl hl1]; exact (hD1.mul hT).mul hR1
  have hp1 := p.monomial (rankOne l) (Matrix.diagonal (left1 l)) (Matrix.diagonal signs) hT
    (MonomialMatrix.diagonal _ (left1_ne l hl hl1)) (MonomialMatrix.diagonal _ signs_ne)
  rw [scale1 l hl hl1] at hp1
  have hp2 := p.monomial (scaled l) (Matrix.diagonal (left2 l)) (Matrix.diagonal (right2 l)) hS
    (MonomialMatrix.diagonal _ (left2_ne l hl)) (MonomialMatrix.diagonal _ (right2_ne l hl))
  rw [scale2 l hl] at hp2
  have he : l⁻¹=u := inv_inv u
  rw [he] at hp2
  have hb := B_unit u hu1
  have hp3 := p.submatrix_equiv (B u⊗ₖ B u) (TensorTools.unit_tensor _ _ hb hb) bitsRow bitsCol
  rw [tensor_scaled,p.tensor _ _ hb hb] at hp3
  norm_num at hp3
  linarith

theorem price (p : MatrixPrice) (H : Matrix (Fin 2) (Fin 2) ℂ)
    (hH : IsUnit H) (hdense : ∀ i j,H i j≠0) : p.value H≤(3:ℝ)/2 := by
  let u := H 0 0*H 1 1/(H 0 1*H 1 0)
  have hu : u≠0 := div_ne_zero (mul_ne_zero (hdense _ _) (hdense _ _))
    (mul_ne_zero (hdense _ _) (hdense _ _))
  have hu1 : u≠1 := by
    intro he
    have he' : H 0 0*H 1 1=H 0 1*H 1 0 := (div_eq_one_iff_eq
      (mul_ne_zero (hdense _ _) (hdense _ _))).mp he
    have hh := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hH)
    apply hh
    simp [Matrix.det_fin_two,he']
  let d : Fin 2 → ℂ := ![(H 0 0)⁻¹,(H 1 0)⁻¹]
  let e : Fin 2 → ℂ := ![1,H 0 0/H 0 1]
  have hd : ∀ i,d i≠0 := by intro i; fin_cases i <;> simp [d,hdense]
  have he : ∀ i,e i≠0 := by intro i; fin_cases i <;> simp [e,hdense]
  have heq : Matrix.diagonal d*H*Matrix.diagonal e=B u := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal_mul,Matrix.mul_diagonal,d,e,B,u,hdense] <;> field_simp [hdense]
  have hp := p.monomial H (Matrix.diagonal d) (Matrix.diagonal e) hH
    (MonomialMatrix.diagonal _ hd) (MonomialMatrix.diagonal _ he)
  rw [heq] at hp
  rw [← hp]
  exact normalized_price p u hu hu1

end ExactFourier.DensePair

end

section
noncomputable section
namespace ExactFourier.Embedded
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem price (p : MatrixPrice) (e : β ↪ α) (A : Matrix β β ℂ) (hA : IsUnit A) :
    p.value (matrix e A)=p.value A := by
  rw [matrix,p.reindex _ _ (Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨hA,isUnit_one⟩),p.identity_pad _ hA]





theorem pair_price (p : MatrixPrice) (i j : α) (hij : i≠j) (s t : ℂ)
    (hs : s≠0) (ht : t≠0) (hst : 1-s*t≠0) :
    IsUnit (1+Matrix.single i j s+Matrix.single j i t) ∧
    p.value (1+Matrix.single i j s+Matrix.single j i t)≤(3:ℝ)/2 := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := !![1,s;t,1]
  have hH : IsUnit H := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (by simpa [H,Matrix.det_fin_two] using hst))
  rw [← pair_matrix i j hij s t]
  refine ⟨unit _ H hH,?_⟩
  rw [price p _ H hH]
  exact DensePair.price p H hH (by intro a b; fin_cases a <;> fin_cases b <;> simp [H,hs,ht])

end ExactFourier.Embedded

end
end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.SymmetricLaplacian
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
noncomputable section
namespace ExactFourier.LinearProduct
open Polynomial
variable {α : Type} [Fintype α] [DecidableEq α]





theorem coeff_one_mul
    {α : Type} [Fintype α] [DecidableEq α] (A B : Matrix α α (Polynomial ℂ)) :
    (A*B).map (fun f => f.coeff 1)=
      A.map (fun f => f.coeff 0)*B.map (fun f => f.coeff 1)+
      A.map (fun f => f.coeff 1)*B.map (fun f => f.coeff 0) := by
  ext i j
  simp [Matrix.mul_apply,Polynomial.finsetSum_coeff,Polynomial.coeff_mul,
    Finset.Nat.antidiagonal_succ,Finset.sum_add_distrib]





@[simp] theorem coeff_one_product (L : List (Matrix α α ℂ)) :
    (product L).map (fun f => f.coeff 1)=L.sum := by
  induction L with
  | nil => ext i j; by_cases h : i=j <;> simp [product,h,Polynomial.coeff_one]
  | cons a L ih =>
    rw [product,coeff_one_mul,coeff_zero_factor,coeff_one_factor,coeff_zero_product,
      ih,one_mul,mul_one,List.sum_cons,add_comm]

@[simp] theorem eval_zero_quotient (L : List (Matrix α α ℂ)) :
    (quotient L).map (evalRingHom 0)=L.sum := by
  have hh := coeff_one_product L
  ext i j
  have he := congrFun (congrFun hh i) j
  change ((product L i j).divX).eval 0=_
  rw [← coeff_zero_eq_eval_zero,Polynomial.coeff_divX]
  exact he

theorem split_product (L : List (Matrix α α ℂ)) : product L=1+(X : Polynomial ℂ)•quotient L := by
  have hh := coeff_zero_product L
  apply Matrix.ext; intro i j
  have he := congrFun (congrFun hh i) j
  have hp : (X : Polynomial ℂ) * (product L i j).divX + Polynomial.C ((product L i j).coeff 0)=product L i j := Polynomial.X_mul_divX_add (product L i j)
  change product L i j=(1 : Matrix α α (Polynomial ℂ)) i j+X*(product L i j).divX
  calc
    _ = X*(product L i j).divX+Polynomial.C ((product L i j).coeff 0) := hp.symm
    _ = _ := by
      rw [add_comm]
      congr 1
      change Polynomial.C ((product L).map (fun f => f.coeff 0) i j)=_
      rw [hh]
      by_cases h : i=j <;> simp [Matrix.one_apply,h]

end ExactFourier.LinearProduct

end
end

section
noncomputable section
namespace ExactFourier.SparseReflection
open Polynomial
variable {α : Type} [Fintype α] [DecidableEq α]

theorem PairTerm.den_ne
    {α : Type} [Fintype α] [DecidableEq α] (u : PairTerm α) : u.den≠0 := by
  intro h
  have hh := congrArg (Polynomial.eval 0) h
  simp [PairTerm.den] at hh

theorem PairTerm.price (p : MatrixPrice) (u : PairTerm α) (s : ℂ) (hs : s∉u.bad) :
    IsUnit (1+s•u.direction) ∧ p.value (1+s•u.direction)≤(3:ℝ)/2 := by
  classical
  have hs0 : s≠0 := by intro h; apply hs; simp [PairTerm.bad,h]
  have hd : 1-(s*u.a)*(s*u.b)≠0 := by
    intro h
    apply hs
    apply Finset.mem_insert_of_mem
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots u.den_ne).mpr
    change u.den.eval s=0
    simp only [PairTerm.den,eval_sub,eval_one,eval_mul,eval_pow,eval_X,eval_C]
    convert h using 1 ; ring
  have he : 1+s•u.direction=1+Matrix.single u.i u.j (s*u.a)+Matrix.single u.j u.i (s*u.b) := by
    ext i j
    simp [PairTerm.direction,Matrix.single,smul_eq_mul,mul_ite,add_assoc]
  rw [he]
  exact Embedded.pair_price p u.i u.j u.hij (s*u.a) (s*u.b)
    (mul_ne_zero hs0 u.ha) (mul_ne_zero hs0 u.hb) hd

theorem pair_list_cost (p : MatrixPrice) (L : List (PairTerm α)) :
    ∃ E : Finset ℂ,∀ s : ℂ,s∉E →
      IsUnit ((LinearProduct.product (L.map PairTerm.direction)).map (evalRingHom s)) ∧
      p.value ((LinearProduct.product (L.map PairTerm.direction)).map (evalRingHom s))≤(3:ℝ)/2*L.length := by
  classical
  induction L with
  | nil => exact ⟨∅,by intro s hs; simp [LinearProduct.product,p.one]⟩
  | cons u L ih =>
    obtain ⟨E,hE⟩ := ih
    refine ⟨u.bad∪E,?_⟩
    intro s hs
    have hsu : s∉u.bad := fun h => hs (Finset.mem_union_left _ h)
    have hse : s∉E := fun h => hs (Finset.mem_union_right _ h)
    obtain ⟨hu,hpu⟩ := u.price p s hsu
    obtain ⟨hL,hpL⟩ := hE s hse
    rw [List.map_cons,LinearProduct.product,Matrix.map_mul,LinearProduct.eval_factor]
    refine ⟨hu.mul hL,?_⟩
    have hh := (p.mul_le _ _ hu hL).trans (add_le_add hpu hpL)
    simpa only [List.length_cons,Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_comm] using hh

theorem diagonal_family (p : MatrixPrice) (d : α → ℂ) :
    ∃ E : Finset ℂ,∀ s : ℂ,s∉E → IsUnit (1+s•Matrix.diagonal d) ∧ p.value (1+s•Matrix.diagonal d)=0 := by
  classical
  let q : Polynomial ℂ := ∏ i, (1+X*Polynomial.C (d i))
  have hq0 : q.eval 0=1 := by simp only [q,Polynomial.eval_prod]; simp
  have hq : q≠0 := by intro h; simp [h] at hq0
  refine ⟨q.roots.toFinset,?_⟩
  intro s hs
  have hqs : q.eval s≠0 := by
    intro h; exact hs (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr h))
  have hd : ∀ i,1+s*d i≠0 := by
    intro i
    exact (Finset.prod_ne_zero_iff.mp (show (∏ j, (1+s*d j))≠0 by simpa only [q,Polynomial.eval_prod,eval_add,eval_one,eval_mul,eval_X,eval_C] using hqs)) i (Finset.mem_univ i)
  have he : 1+s•Matrix.diagonal d=Matrix.diagonal (fun i=>1+s*d i) := by
    ext i j; by_cases h : i=j <;> simp [Matrix.diagonal,h]
  rw [he]
  have hm := MonomialMatrix.diagonal _ hd
  have hu := MonomialMatrix.unit _ hm
  exact ⟨hu,(p.zero_iff _ hu).mpr hm⟩

/-- The exact polynomial tangent used in the first sparse-reflection specialization. -/
theorem exists_tangent_oai (p : MatrixPrice) (d : α → ℂ) (L : List (PairTerm α)) :
    ∃ Q : Matrix α α (Polynomial ℂ),∃ E : Finset ℂ,
      Q.map (evalRingHom 0)=Matrix.diagonal d+(L.map PairTerm.direction).sum ∧
      ∀ s : ℂ,s∉E → IsUnit (1+s•Q.map (evalRingHom s)) ∧
        p.value (1+s•Q.map (evalRingHom s))≤(3:ℝ)/2*L.length := by
  classical
  obtain ⟨E1,hE1⟩ := diagonal_family p d
  obtain ⟨E2,hE2⟩ := pair_list_cost p L
  let W := Matrix.diagonal d::L.map PairTerm.direction
  refine ⟨LinearProduct.quotient W,E1∪E2,?_,?_⟩
  · rw [LinearProduct.eval_zero_quotient]; rfl
  · intro s hs
    have hs1 : s∉E1 := fun h => hs (Finset.mem_union_left _ h)
    have hs2 : s∉E2 := fun h => hs (Finset.mem_union_right _ h)
    obtain ⟨hD,hpD⟩ := hE1 s hs1
    obtain ⟨hL,hpL⟩ := hE2 s hs2
    have he : (LinearProduct.product W).map (evalRingHom s)=
        1+s•(LinearProduct.quotient W).map (evalRingHom s) := by
      rw [LinearProduct.split_product,Matrix.map_add _ (map_add (evalRingHom s)),CellPoly.map_smul]
      simp
    rw [← he]
    dsimp only [W,LinearProduct.product]
    rw [Matrix.map_mul,LinearProduct.eval_factor]
    refine ⟨hD.mul hL,?_⟩
    have hh := p.mul_le _ _ hD hL
    rw [hpD,zero_add] at hh
    exact hh.trans hpL

end ExactFourier.SparseReflection

end
end

end OAI
end

theorem OAI.ExactFourier.SparseReflection.exists_tangent : type_of% @OAI.ExactFourier.SparseReflection.exists_tangent_oai := @OAI.ExactFourier.SparseReflection.exists_tangent_oai

end

section -- 7cdfcc6a-91b2-401d-bb87-0f23cd0d765e


section
-- module Solutions.OAIQW_ExactFourier.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. -/
section OAICompat434


end OAICompat434

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.Shears
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier











end ExactFourier

namespace ExactFourier







end ExactFourier

namespace ExactFourier











end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.Prices
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier













end ExactFourier

namespace ExactFourier





end ExactFourier

namespace ExactFourier









end ExactFourier

namespace ExactFourier
open scoped Kronecker

namespace MatrixPrice













end MatrixPrice
end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.PortMatrices
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

universe fourierU1 fourierU2

section

namespace ExactFourier







end ExactFourier

namespace ExactFourier



















end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.LinearDAG
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier







end ExactFourier

namespace ExactFourier



end ExactFourier

namespace ExactFourier





end ExactFourier

namespace ExactFourier



end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.TensorTools
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/-! Exact finite tensor and disjoint-block constructions for the triangular
monotonicity experiment in 05-corners:130–201. -/
namespace ExactFourier
open scoped Kronecker BigOperators
namespace TensorTools

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

 

 

 



end TensorTools
end ExactFourier

end

section
/-! Two cell programs sharing only their persistent state space. Unlike the
triangular experiment, no invertibility of the state block is assumed. -/
namespace ExactFourier
open TensorTools
namespace CellJoin
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]







end CellJoin
end ExactFourier

end

section
namespace ExactFourier.Triangular
open scoped Kronecker BigOperators
open TensorTools

variable {α β σ κ : Type} [Fintype α] [Fintype β] [Fintype σ] [Fintype κ]
  [DecidableEq α] [DecidableEq β] [DecidableEq σ] [DecidableEq κ]

 

 

 

 

end ExactFourier.Triangular

end

section
/-! Whole-row-block compression used in the proof of triangular monotonicity
(05-corners.tex:145–209). Only the block-copy index is changed; individual rows
of a spatial block are never independently mixed. -/
namespace ExactFourier.RowCompression
open scoped BigOperators

section Splitting
variable {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F]





end Splitting
section Matrices
variable {K α β : Type*} [Field K] [Fintype α] [DecidableEq α]





end Matrices
end ExactFourier.RowCompression

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.SparseShear
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/-! Sparse whole-block cancellations in triangular monotonicity. -/
namespace ExactFourier
open scoped BigOperators

namespace MatrixPrice
variable (p : MatrixPrice)
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]









end MatrixPrice
end ExactFourier

end

section
/-! Normalized whole-row-block tensor recursion and its sparse generators.
The change of basis acts only on the call index, as in corner:eq:actual-row-block. -/
namespace ExactFourier.Triangular
open scoped Kronecker BigOperators
open TensorTools
variable {α β σ κ : Type} [Fintype α] [Fintype β] [Fintype σ] [Fintype κ]
  [DecidableEq α] [DecidableEq β] [DecidableEq σ] [DecidableEq κ]















end ExactFourier.Triangular

end

section
namespace ExactFourier.Triangular
open scoped Kronecker BigOperators
open TensorTools

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]













end ExactFourier.Triangular

end

section
namespace ExactFourier.Triangular
open scoped Kronecker BigOperators
open TensorTools
variable {α σ κ : Type} [Fintype α] [Fintype σ] [Fintype κ]
  [DecidableEq α] [DecidableEq σ] [DecidableEq κ]











end ExactFourier.Triangular

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.Triangular
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/-! Triangular monotonicity, 05-corners:116–209. The arbitrary block-copy basis
change is paid on both sides and cancels exactly, not estimated or assumed free. -/
namespace ExactFourier
open scoped Kronecker BigOperators
open Triangular TensorTools
namespace MatrixPrice
variable (p : MatrixPrice)
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]







end MatrixPrice
end ExactFourier

end

section
/-! Exact coefficient-basis truncation, as used in the time cascade and feedback
proof on the path to the absent finite-win main theorem. Time comes first. -/

namespace ExactFourier.CoefficientTime
open scoped BigOperators Kronecker















end ExactFourier.CoefficientTime

end

section
namespace ExactFourier
open scoped BigOperators
open TensorTools

namespace MatrixPrice
variable (p : MatrixPrice) {α : Type} [Fintype α] [DecidableEq α]





end MatrixPrice
end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.StreamSeries
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/-! The finite-coefficient meaning of the cell transfer H(z). The geometric
resolvent is defined coefficientwise, without assumptions on D. -/
namespace ExactFourier
open scoped BigOperators
namespace CellSeries
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]





end CellSeries
end ExactFourier

end

section
/-! Literal finite cell word, one persistent state carried through t fresh data
blocks. All coordinates are allowed arbitrary initial values. -/
namespace ExactFourier
open TensorTools CoefficientTime
open scoped BigOperators
namespace CellStream
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]





variable (M : Matrix α α ℂ) (C : Matrix α β ℂ) (B : Matrix β α ℂ) (D : Matrix β β ℂ)









end CellStream
end ExactFourier

end

section
/-! Sequential tensor-axis programs share the full data space but have disjoint
persistent state spaces. The ordering of all noncommuting factors is explicit. -/
namespace ExactFourier
open TensorTools
namespace AxisJoin
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]







end AxisJoin
end ExactFourier

end

section
/-! Parallel lifts of a finite stream. Time remains outermost, and no additional
coordinates are inserted. -/
namespace ExactFourier
open CoefficientTime TensorTools
open scoped Kronecker
namespace TimeLifts
variable {σ ρ α β : Type} [Fintype σ] [Fintype ρ] [Fintype α] [Fintype β]
  [DecidableEq σ] [DecidableEq ρ] [DecidableEq α] [DecidableEq β]














end TimeLifts
end ExactFourier

end

section
/-! The same exact tensor index for scalar, polynomial, and series matrices.
The zero tensor power has one coordinate and is identity. -/
namespace ExactFourier
open scoped Kronecker BigOperators
open Triangular TensorTools
namespace TensorAxis

variable {α : Type} [Fintype α] [DecidableEq α]
variable {R S : Type} [CommSemiring R] [CommSemiring S]







end TensorAxis
end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.CascadeWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier
open scoped Kronecker BigOperators
open TensorAxis CoefficientTime TensorTools
namespace Cascade

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]





variable (M : Matrix α α ℂ) (C : Matrix α β ℂ) (B : Matrix β α ℂ) (D : Matrix β β ℂ)







end Cascade
end ExactFourier

end

section
/-! Polynomial clearing for the cascade (05-corners:327–369). No inverse of D
and no genericity of evaluation points is used. -/
namespace ExactFourier
namespace CellPoly
open Polynomial
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]




















end CellPoly
end ExactFourier

end

section
namespace ExactFourier
open scoped Kronecker
open TensorAxis
namespace Cascade
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable {R : Type} [CommSemiring R]









end Cascade
end ExactFourier

end

section
namespace ExactFourier
open scoped BigOperators Kronecker
namespace PolynomialMatrix
variable {ι κ τ υ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype υ]











end PolynomialMatrix
namespace Cascade
open PolynomialMatrix TensorAxis
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]





end Cascade
end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.CircuitExtensions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier









end ExactFourier

end

section
/-! Finite-index wrappers for the exact charged DAG model. These are used for the
state-clearing tensor-axis maps in the cascade and coefficient boundary cost. -/
namespace ExactFourier
open scoped BigOperators Kronecker

namespace TypedDAG
variable {ι κ τ υ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype υ]


























end TypedDAG
end ExactFourier

end

section
/-! Charged scalar DAGs for the tensor-axis local maps used in the cascade. -/
namespace ExactFourier
open scoped Kronecker
namespace TypedDAG
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]





variable {α : Type} [Fintype α] [DecidableEq α]





end TypedDAG
end ExactFourier

end

section
/-! Exact charged reconstruction of coefficient vectors from finitely many
scalar evaluations. All interpolation constants are prechosen and charged;
no pole avoidance or analytic limit is used. -/
namespace ExactFourier
open scoped BigOperators
namespace PolynomialDAG
variable {ι κ : Type} [Fintype ι] [Fintype κ]













end PolynomialDAG
end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.ClearedCircuit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/-! The O_K(k² n^k) evaluation DAG and O_K((k+1)³ n^k) coefficient
DAG for the literal polynomial state correction, uniform in truncation length. -/
namespace ExactFourier
open scoped Kronecker
open TensorAxis TypedDAG PolynomialDAG
namespace Cascade
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]







end Cascade
end ExactFourier

end

section
/-! Exact finite elimination of initial-state contamination. No corner principle
is used: only the already proved triangular monotonicity and dirty shear replay. -/
namespace ExactFourier
open scoped Kronecker BigOperators

namespace TypedDAG
variable {ι κ : Type} [Fintype ι] [Fintype κ]




end TypedDAG

namespace MatrixPrice
variable (p : MatrixPrice) {α β : Type} [Fintype α] [Fintype β]
  [DecidableEq α] [DecidableEq β]



end MatrixPrice
end ExactFourier

end

section
/-! Radix-two algebra used by the scalar-convolution bound in the missing main
proof. This is the ordinary O(n log n) support algorithm, NOT a main saving. -/
namespace ExactFourier.RadixTwo
open scoped BigOperators
open Polynomial























end ExactFourier.RadixTwo

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.FFTCircuit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/-! The exact radix-two DAG needed by scalar convolution in the missing main proof.
All multiplies by the roots and normalization scalars are charged. -/
namespace ExactFourier.RadixTwo
open scoped BigOperators



end ExactFourier.RadixTwo

end

section
/-! The uniform scalar-convolution main dependency. All operations are charged;
truncated series and constants may vary with the requested length. -/
namespace ExactFourier.ScalarConvolution
open Polynomial CoefficientTime RadixTwo
open scoped BigOperators

















end ExactFourier.ScalarConvolution

end

section
/-! Unsigned scalar preprocessing and exact elimination of the cleared
initial-state response, using triangular monotonicity only. -/
namespace ExactFourier
open scoped Kronecker
open CoefficientTime TensorTools
namespace CoefficientTime
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]





end CoefficientTime
namespace MatrixPrice
variable (p : MatrixPrice) {α β : Type} [Fintype α] [Fintype β]
  [DecidableEq α] [DecidableEq β]



end MatrixPrice
end ExactFourier

end

section
namespace ExactFourier
open scoped Kronecker
open TensorAxis CoefficientTime PolynomialDAG
namespace Cascade
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]







end Cascade
end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.Boundary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier.Boundary
open Polynomial
open scoped BigOperators





















end ExactFourier.Boundary

end

section
/-! Literal relation between modulus multiplication and the supported correction.
This is the missing interface at 06-feedback:86--196, not an assumed theorem.
Noncommutative coefficient matrices remain ordered J_i G_j. -/
namespace ExactFourier.Boundary
open Polynomial
open CoefficientTime
open scoped Kronecker BigOperators











end ExactFourier.Boundary

namespace ExactFourier.Boundary
open Polynomial CoefficientTime
open scoped Kronecker BigOperators













end ExactFourier.Boundary

namespace ExactFourier.Boundary
open Polynomial CoefficientTime
open scoped Kronecker BigOperators



end ExactFourier.Boundary

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.CascadeLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/-! The real limit used by the cascade-to-corner argument. Only the fixed real
prices are compared; no continuity of a price functional is used. -/
namespace ExactFourier
open Filter Topology





end ExactFourier

end

section
/-! Invertible corners in block form, obtained from the exact uniform cascade,
not by deleting paid coordinates or assuming price continuity. -/
namespace ExactFourier
open TensorAxis CoefficientTime
namespace MatrixPrice
variable (p : MatrixPrice)
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]



end MatrixPrice
end ExactFourier

end

section
/-! Literal arbitrary invertible square submatrix theorem, and its one-way DAG
corollary. Independent permutations use only the standing monomial law. -/
namespace ExactFourier
namespace MatrixPrice
variable (p : MatrixPrice)
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]



end MatrixPrice

namespace MatrixPrice
variable (p : MatrixPrice)
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]





end MatrixPrice

namespace TypedDAG
variable {ι : Type} [Fintype ι] [DecidableEq ι]

end TypedDAG
end ExactFourier

end

section
/-! Charged common-generator circuits for the active coefficient boundary.
Generator outputs are shared across output times; every scalar weight is charged. -/
namespace ExactFourier
open scoped BigOperators
namespace TypedDAG
variable {α β γ ι : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype ι]







end TypedDAG
end ExactFourier

end

section
/-! Uniform O((k+1)^2 n^k) DAGs for each tensor coefficient, with no
invertibility assumptions at interpolation nodes. -/
namespace ExactFourier
open TensorAxis PolynomialDAG PolynomialMatrix
namespace Boundary
variable {α : Type} [Fintype α] [DecidableEq α]



end Boundary
end ExactFourier

end

section
/-! The exact disjoint active set and its direct-summand price. -/
namespace ExactFourier.Boundary
open scoped BigOperators



variable {ι : Type} [Fintype ι] [DecidableEq ι]





end ExactFourier.Boundary

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.BoundaryActiveCircuit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/-! Common ordered spatial generators for the active boundary DAG. Scalar
weights may be arbitrarily large and depend on the modulus; every use is charged. -/
namespace ExactFourier.Boundary
open scoped BigOperators
open TensorAxis PolynomialMatrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]





end ExactFourier.Boundary

end

section
/-! Uniform sixth-degree active correction bound. No inverse evaluation circuit
and no bound on scalar interpolation weights is used. -/
namespace ExactFourier.Boundary
open TensorAxis PolynomialMatrix
variable {α : Type} [Fintype α] [DecidableEq α]





end ExactFourier.Boundary

end

section
/-! Uniform scalar-prefix price; the untouched suffix is restored literally. -/
namespace ExactFourier.ScalarConvolution
open CoefficientTime







end ExactFourier.ScalarConvolution

end

section
namespace ExactFourier.MatrixPrice
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]











end ExactFourier.MatrixPrice

end

section
/-! Uniform coefficient-boundary comparison, 06-feedback:20--46. All modulus
coefficients are literal charged constants. The estimate even holds at short
lengths; its intended use is t>k*deg G. -/
namespace ExactFourier.Boundary
open PolynomialMatrix TensorAxis CoefficientTime
open scoped Kronecker
variable {α : Type} [Fintype α] [DecidableEq α]



end ExactFourier.Boundary

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.PolynomialClearing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier
open TensorAxis CoefficientTime
open scoped Kronecker
namespace Boundary
variable {α : Type} [Fintype α] [DecidableEq α]





end Boundary
end ExactFourier

end

section
/-! Exact finite Taylor change of coefficient basis. -/
namespace ExactFourier.Taylor
open Polynomial
open scoped BigOperators Kronecker











variable {α : Type} [Fintype α] [DecidableEq α]



end ExactFourier.Taylor

end

section
namespace ExactFourier.Taylor
open Polynomial CoefficientTime
open scoped Kronecker





variable {α : Type} [Fintype α] [DecidableEq α]







end ExactFourier.Taylor

end

section
namespace ExactFourier.CellPoly
open Polynomial
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]











end ExactFourier.CellPoly

end

section
/-! The real limit used by the boundary comparison argument. Only the fixed real
prices are compared; no continuity of a price functional is used. -/
namespace ExactFourier
open Filter Topology





end ExactFourier

end

section
/-! The literal feedback law; the state block D is not assumed invertible.
The limiting inequalities compare fixed matrix prices, never their continuity. -/
namespace ExactFourier.MatrixPrice
open TensorAxis CoefficientTime Polynomial
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]



end ExactFourier.MatrixPrice

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.PivotAlgebra
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier.MatrixPrice





end ExactFourier.MatrixPrice

end

section
namespace ExactFourier
open scoped Kronecker
variable {β : Type} [Fintype β] [DecidableEq β]





namespace MatrixPrice

end MatrixPrice
end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.SignedPrice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier.Similarity
variable {α : Type} [Fintype α] [DecidableEq α]

theorem one (U : Matrix α α ℂ) (hU : IsUnit U) : conj U 1=1 := by
  rw [conj,mul_one,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU)]

theorem add (U A B : Matrix α α ℂ) : conj U (A+B)=conj U A+conj U B := by
  simp [conj,mul_add,add_mul]
theorem sub (U A B : Matrix α α ℂ) : conj U (A-B)=conj U A-conj U B := by
  simp [conj,mul_sub,sub_mul]
theorem smul (U A : Matrix α α ℂ) (c : ℂ) : conj U (c•A)=c•conj U A := by
  simp [conj]
theorem zero (U : Matrix α α ℂ) : conj U 0=0 := by simp [conj]

theorem mul (U A B : Matrix α α ℂ) (hU : IsUnit U) :
    conj U A*conj U B=conj U (A*B) := by
  calc
    _ = U*A*(U⁻¹*U)*B*U⁻¹ := by simp only [conj]; noncomm_ring
    _ = _ := by rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hU)]; simp [conj,mul_assoc]

theorem unit (U A : Matrix α α ℂ) (hU : IsUnit U) (hA : IsUnit A) : IsUnit (conj U A) :=
  (hU.mul hA).mul (Matrix.isUnit_nonsing_inv_iff.mpr hU)

theorem diagonal_linear (U : Matrix α α ℂ) (hU : IsUnit U) (a : α → ℂ) (t : ℂ) :
    1+t•conj U (Matrix.diagonal a)=conj U (Matrix.diagonal (fun i=>1+t*a i)) := by
  have he : Matrix.diagonal (fun i=>1+t*a i)=(1 : Matrix α α ℂ)+t•Matrix.diagonal a := by
    ext i j; by_cases h : i=j <;> simp [Matrix.diagonal,h]
  rw [he,add,smul,one U hU]

theorem diagonal_linear_sub (U : Matrix α α ℂ) (hU : IsUnit U) (a : α → ℂ) (t : ℂ) :
    1-t•conj U (Matrix.diagonal a)=conj U (Matrix.diagonal (fun i=>1-t*a i)) := by
  simpa [sub_eq_add_neg] using diagonal_linear U hU a (-t)

end ExactFourier.Similarity

end

section
noncomputable section
namespace ExactFourier.RealMatrix
variable {α : Type} [Fintype α] [DecidableEq α]

theorem map_mul
    {α : Type} [Fintype α] [DecidableEq α] (A B : Matrix α α ℝ) : complex (A*B)=complex A*complex B := by
  exact Matrix.map_mul (f := Complex.ofRealHom)

theorem unit (A : Matrix α α ℝ) (h : IsUnit A) : IsUnit (complex A) := by
  obtain ⟨B,hB⟩ := isUnit_iff_exists_inv'.mp h
  apply isUnit_iff_exists_inv'.mpr
  refine ⟨complex B,?_⟩
  rw [← map_mul,hB,map_one]

theorem inv (A : Matrix α α ℝ) (h : IsUnit A) : complex A⁻¹=(complex A)⁻¹ := by
  apply (unit A h).mul_right_cancel
  rw [← map_mul,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h),map_one]
  rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (unit A h))]

theorem diagonalization (A : Matrix α α ℝ) (hA : A.IsSymm) :
    ∃ U : Matrix α α ℝ,∃ a : α → ℝ,IsUnit U ∧ U⁻¹=U.transpose ∧
      A=U*Matrix.diagonal a*U⁻¹ := by
  have ha : A.IsHermitian := by
    change A.conjTranspose=A
    ext i j
    simpa [Matrix.conjTranspose] using congrFun (congrFun hA i) j
  let U : Matrix α α ℝ := ha.eigenvectorUnitary
  have ho : U*U.transpose=1 := by
    simpa only [Unitary.coe_star,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_mul_star_self ha.eigenvectorUnitary
  have hU : IsUnit U := isUnit_iff_exists_inv.mpr ⟨U.transpose,ho⟩
  have hi : U⁻¹=U.transpose := by
    apply hU.mul_left_cancel
    rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU)]
    exact ho.symm
  refine ⟨U,ha.eigenvalues,hU,hi,?_⟩
  rw [hi]
  simpa only [Unitary.conjStarAlgAut_apply,Function.comp_def,RCLike.ofReal_real_eq_id, id_eq,
    Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using ha.spectral_theorem

theorem complex_re
    {α : Type} [Fintype α] [DecidableEq α] (A : Matrix α α ℂ) (hA : ∀ i j,star (A i j)=A i j) :
    complex (A.map Complex.re)=A := by
  ext i j
  apply Complex.ext
  · simp [complex]
  · have hh := congrArg Complex.im (hA i j)
    simp only [Complex.star_def,Complex.conj_im] at hh
    simp only [complex,Matrix.map_apply,Complex.ofReal_im]
    linarith

theorem re_symm
    {α : Type} [Fintype α] [DecidableEq α] (A : Matrix α α ℂ) (hA : A.IsSymm) : (A.map Complex.re).IsSymm := by
  ext i j
  exact congrArg Complex.re (congrFun (congrFun hA i) j)

end ExactFourier.RealMatrix

end
end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.SymmetricLaplacian
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier
open Polynomial
variable {α : Type} [Fintype α] [DecidableEq α]

theorem det_ne_zero_of_eval_unit (G : Matrix α α (Polynomial ℂ)) (z0 : ℂ)
    (hG : IsUnit (G.map (eval z0))) : G.det≠0 := by
  intro he
  have hdu := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hG)
  apply hdu
  have hh := RingHom.map_det (evalRingHom z0) G
  rw [he,map_zero] at hh
  exact hh.symm

theorem unit_eval_of_not_mem_roots (G : Matrix α α (Polynomial ℂ)) (hG : G.det≠0)
    (s : ℂ) (hs : s∉G.det.roots.toFinset) : IsUnit (G.map (eval s)) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  intro he
  apply hs
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots hG).mpr
  exact (RingHom.map_det (evalRingHom s) G).trans he

end ExactFourier

end

section
noncomputable section
namespace ExactFourier.LinearProduct
open Polynomial
variable {α : Type} [Fintype α] [DecidableEq α]









end ExactFourier.LinearProduct

end
end

section
noncomputable section
namespace ExactFourier.MatrixPrice
open scoped Matrix
variable {α : Type} [Fintype α] [DecidableEq α]

theorem cayley_unit (A : Matrix α α ℂ) (t : ℂ)
    (hp : IsUnit (1+t•A)) (hm : IsUnit (1-t•A)) : IsUnit (cayley A t) :=
  hp.mul (Matrix.isUnit_nonsing_inv_iff.mpr hm)

theorem cayley_denominator
    {α : Type} [Fintype α] [DecidableEq α] (A : Matrix α α ℂ) (e t : ℂ) (het : e+t≠0) :
    1-(t/(e+t))•(1+e•A)=(e/(e+t))•(1-t•A) := by
  ext i j
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  field_simp
  ; ring

theorem cayley_response (A : Matrix α α ℂ) (e t : ℂ)
    (he : e≠0) (het : e+t≠0) (hm : IsUnit (1-t•A)) :
    CellPoly.feedback ((e-t)•1) (1+e•A) ((2*e)•1) (1+e•A) (t/(e+t))=
      (e+t)•cayley A t := by
  let K := 1+e•A
  let W := 1-(t/(e+t))•K
  have heq : W=(e/(e+t))•(1-t•A) := cayley_denominator A e t het
  have hu : IsUnit W := by rw [heq]; exact scalar_unit _ hm _ (div_ne_zero he het)
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  apply hu.mul_right_cancel
  change CellPoly.feedback ((e-t)•1) K ((2*e)•1) K (t/(e+t))*W=_
  have hL : CellPoly.feedback ((e-t)•1) K ((2*e)•1) K (t/(e+t))*W=
      (e-t)•W+((t/(e+t))*(2*e))•K := by
    simp only [CellPoly.feedback,add_mul,Matrix.smul_mul,Matrix.mul_smul,mul_one,one_mul,smul_smul]
    change (e-t)•W+((t/(e+t))*(2*e))•(K*W⁻¹*W)=_
    rw [Matrix.nonsing_inv_mul_cancel_right _ _ hd]
  rw [hL,heq,cayley,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hm),mul_one,smul_smul]
  ext i j
  simp only [K,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  field_simp
  ; ring

theorem cayley_feedback (p : MatrixPrice) (A : Matrix α α ℂ) (e t : ℂ)
    (he : e≠0) (hep : e+t≠0) (hem : e-t≠0)
    (hK : IsUnit (1+e•A)) (hp : IsUnit (1+t•A)) (hm : IsUnit (1-t•A)) :
    p.value (cayley A t)≤p.value (1+e•A)+2*Fintype.card α := by
  let K := 1+e•A
  let P : Matrix (Fin 2) (Fin 2) ℂ := !![e-t,1;2*e,1]
  have hP : IsUnit P := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    have hd : P.det=-(e+t) := by simp [P,Matrix.det_fin_two]; ring
    rw [hd]; exact neg_ne_zero.mpr hep
  let F := Matrix.fromBlocks ((e-t)•(1 : Matrix α α ℂ)) K ((2*e)•1) K
  have hf : F=pairLayer P*Matrix.fromBlocks (1 : Matrix α α ℂ) 0 0 K := by
    simp [F,pairLayer_eq,P,Matrix.fromBlocks_multiply]
  have hF : IsUnit F := by
    rw [hf]; exact (pairLayer_unit P hP).mul (Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one,hK⟩)
  have hM : IsUnit ((e-t)•(1 : Matrix α α ℂ)) := scalar_unit _ isUnit_one _ hem
  have hW : IsUnit (1-(t/(e+t))•K) := by
    rw [cayley_denominator A e t hep]; exact scalar_unit _ hm _ (div_ne_zero he hep)
  have hr := cayley_response A e t he hep hm
  have hCu := cayley_unit A t hp hm
  have hH : IsUnit (CellPoly.feedback ((e-t)•1) K ((2*e)•1) K (t/(e+t))) := by
    rw [hr]; exact scalar_unit _ hCu _ hep
  have hb := p.feedback ((e-t)•1) K ((2*e)•1) K (t/(e+t)) hM hF hW hH
  rw [hr,p.scalar _ hCu _ hep] at hb
  have hc := p.mul_le (pairLayer (β := α) P) (Matrix.fromBlocks 1 0 0 K)
    (pairLayer_unit P hP) (Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one,hK⟩)
  rw [← hf,p.directSum _ _ isUnit_one hK,p.one,zero_add] at hc
  have hl := p.pair_layer (β := α) P hP
  linarith

end ExactFourier.MatrixPrice

end
end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.DiagonalBlocks
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier
open scoped BigOperators
variable {α : Type} [Fintype α] [DecidableEq α]

namespace MatrixPrice

theorem diagonal_blocks (p : MatrixPrice) (t : ℕ) (A : Fin t → Matrix α α ℂ)
    (hA : ∀ i, IsUnit (A i)) :
    IsUnit (diagonalBlocks A) ∧ p.value (diagonalBlocks A)=∑ i, p.value (A i) := by
  have hu := (p.blocks_lower t (diagonalBlocks A) A hA
    (by intros; simp [diagonalBlocks])
    (by intro i j a b hij; simp [diagonalBlocks,ne_of_lt hij])).1
  refine ⟨hu,?_⟩
  induction t with
  | zero =>
    have he : diagonalBlocks A=1 := by ext i j; exact Fin.elim0 i.1
    rw [he,p.one]; simp
  | succ t ih =>
    have hD : IsUnit (diagonalBlocks (fun i : Fin t => A i.succ)) :=
      (p.blocks_lower t _ _ (fun i => hA i.succ)
        (by intros; simp [diagonalBlocks])
        (by intro i j a b hij; simp [diagonalBlocks,ne_of_lt hij])).1
    have he : Matrix.reindex (timeSplit t α) (timeSplit t α) (diagonalBlocks A)=
        Matrix.fromBlocks (A 0) 0 0 (diagonalBlocks (fun i : Fin t => A i.succ)) := by
      ext i j
      rcases i with a|⟨i,a⟩ <;> rcases j with b|⟨j,b⟩ <;>
        simp [Matrix.reindex_apply,Matrix.submatrix_apply,timeSplit,diagonalBlocks,
          Ne.symm (Fin.succ_ne_zero _)]
    rw [← p.reindex (timeSplit t α) _ hu,he,p.directSum _ _ (hA 0) hD,
      ih _ (fun i => hA i.succ) hD,Fin.sum_univ_succ]

end MatrixPrice
end ExactFourier

end

section
namespace ExactFourier.RootEvaluation
open Polynomial
open scoped BigOperators Kronecker

theorem fourier_unit (t : ℕ) (ht : 0<t) (ω : ℂ) (hω : IsPrimitiveRoot ω t) :
    IsUnit (fourier t ω) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  rw [fourier_mulVec,fourier_mulVec] at h
  have hh := congrArg (RadixTwo.eval t ω⁻¹) h
  rw [RadixTwo.eval_inverse ht ω hω,RadixTwo.eval_inverse ht ω hω] at hh
  funext i
  exact mul_left_cancel₀ (by exact_mod_cast Nat.ne_of_gt ht : (t:ℂ)≠0) (congrFun hh i)

theorem fourier_price (p : MatrixPrice) (j : ℕ) (ω : ℂ)
    (hω : IsPrimitiveRoot ω (2^j)) :
    p.value (fourier (2^j) ω) ≤ (26/Real.log 2)*(2^j:ℝ)*Real.log (2*2^j) := by
  obtain ⟨C,hC,hE⟩ := RadixTwo.exists_fft_dag j ω hω
  have hu := fourier_unit (2^j) (by positivity) ω hω
  have hprice := (p.le_shear _ hu).trans (p.rectangularShear_bound C _ hE)
  have hsize : (C.size:ℝ)≤3*(j:ℝ)*2^j := by exact_mod_cast hC
  have hlog : Real.log (2*2^j) = ((j:ℝ)+1)*Real.log 2 := by
    rw [← pow_succ',Real.log_pow]
    push_cast; ring
  rw [hlog]
  have hlog0 : Real.log 2≠0 := ne_of_gt (Real.log_pos (by norm_num))
  have he : (26/Real.log 2)*(2^j:ℝ)*(((j:ℝ)+1)*Real.log 2)=26*2^j*((j:ℝ)+1) := by field_simp
  rw [he]
  push_cast at hprice
  nlinarith [pow_pos (by norm_num : (0:ℝ)<2) j]

theorem matrix_eq (t : ℕ) (ω a : ℂ) :
    matrix t ω a=fourier t ω*Matrix.diagonal (fun j : Fin t => a^j.val) := by
  ext i j
  simp [matrix,fourier,Matrix.mul_diagonal,mul_pow,pow_mul,mul_comm]

theorem matrix_unit (t : ℕ) (ht : 0<t) (ω a : ℂ)
    (hω : IsPrimitiveRoot ω t) (ha : a≠0) : IsUnit (matrix t ω a) := by
  rw [matrix_eq]
  exact (fourier_unit t ht ω hω).mul
    (Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr (fun j => isUnit_iff_ne_zero.mpr (pow_ne_zero _ ha))))

theorem matrix_price (p : MatrixPrice) (j : ℕ) (ω a : ℂ)
    (hω : IsPrimitiveRoot ω (2^j)) (ha : a≠0) :
    p.value (matrix (2^j) ω a)≤(26/Real.log 2)*(2^j:ℝ)*Real.log (2*2^j) := by
  rw [matrix_eq,← one_mul (fourier (2^j) ω),p.monomial _ _ _
    (fourier_unit _ (by positivity) ω hω) MonomialMatrix.one
    (MonomialMatrix.diagonal _ (fun i => pow_ne_zero _ ha))]
  exact fourier_price p j ω hω

end ExactFourier.RootEvaluation

end

section
namespace ExactFourier.RootEvaluation
open Polynomial
open scoped Kronecker BigOperators

theorem coefficient_sum (t : ℕ) (ω a : ℂ) (f : Polynomial ℂ)
    (hf : f.natDegree<t) (i : Fin t) :
    f.eval (a*ω^i.val)=∑ j : Fin t, matrix t ω a i j*f.coeff j.val := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow' hf]
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  simp only [matrix,mul_comm]

theorem eval_remainder (ℓ f : Polynomial ℂ) (s : ℂ) (hs : ℓ.eval s=0) :
    (f%ₘℓ).eval s=f.eval s := by
  rw [modByMonic_eq_sub_mul_div,eval_sub,eval_mul,hs,zero_mul,sub_zero]

variable {α : Type} [Fintype α] [DecidableEq α]

theorem intertwine (t : ℕ) (ht : 0<t) (ω a : ℂ) (ℓ : Polynomial ℂ)
    (hℓ : ℓ.Monic) (hℓt : ℓ.natDegree=t) (hs : ∀ i : Fin t,ℓ.eval (a*ω^i.val)=0)
    (G : Matrix α α (Polynomial ℂ)) :
    (matrix t ω a ⊗ₖ (1 : Matrix α α ℂ))*Boundary.modulusMatrix t ℓ G =
      diagonalBlocks (fun i : Fin t => G.map (eval (a*ω^i.val)))*
        (matrix t ω a ⊗ₖ (1 : Matrix α α ℂ)) := by
  ext ⟨ai,aj⟩ ⟨bi,bj⟩
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.one_apply,
    diagonalBlocks,ite_mul,mul_ite,mul_one,mul_zero,zero_mul]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have hne : ℓ≠1 := by
    intro he
    have hh := congrArg Polynomial.natDegree he
    rw [hℓt] at hh
    simp only [natDegree_one] at hh
    omega
  have hd := natDegree_modByMonic_lt (G aj bj*X^bi.val) hℓ hne
  rw [hℓt] at hd
  simp only [Boundary.modulusMatrix,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [← coefficient_sum t ω a _ hd ai,eval_remainder _ _ _ (hs ai)]
  simp [eval_mul,eval_pow,eval_X,matrix,mul_comm]

theorem root_modulus (t : ℕ) (ht : 0<t) (ω a : ℂ) (hω : IsPrimitiveRoot ω t)
    (i : Fin t) : (X^t-C (a^t) : Polynomial ℂ).eval (a*ω^i.val)=0 := by
  obtain ⟨size, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  simp only [eval_sub,eval_pow,eval_X,eval_C,mul_pow,← pow_mul]
  rw [Nat.mul_comm i.val size.succ,pow_mul,hω.pow_eq_one,one_pow,mul_one,sub_self]

end ExactFourier.RootEvaluation

end

section
namespace ExactFourier.RootEvaluation
open Polynomial TensorAxis
open scoped Kronecker BigOperators
variable {α : Type} [Fintype α] [DecidableEq α]

theorem modulus_upper (p : MatrixPrice) (j : ℕ) (ω a : ℂ)
    (hω : IsPrimitiveRoot ω (2^j)) (ha : a≠0)
    (G : Matrix α α (Polynomial ℂ))
    (hG : ∀ i : Fin (2^j),IsUnit (G.map (eval (a*ω^i.val)))) :
    IsUnit (Boundary.modulusMatrix (2^j) (X^(2^j)-C (a^(2^j))) G) ∧
      p.value (Boundary.modulusMatrix (2^j) (X^(2^j)-C (a^(2^j))) G) ≤
        (∑ i : Fin (2^j),p.value (G.map (eval (a*ω^i.val))))+
          2*(Fintype.card α:ℝ)*(26/Real.log 2)*(2^j:ℝ)*Real.log (2*2^j) := by
  let t : ℕ := 2^j
  have ht : 0<t := by dsimp [t]; positivity
  let ℓ : Polynomial ℂ := X^t-C (a^t)
  have hℓ : ℓ.Monic := monic_X_pow_sub_C _ (Nat.ne_of_gt ht)
  have hℓt : ℓ.natDegree=t := natDegree_X_pow_sub_C
  let P := matrix t ω a ⊗ₖ (1 : Matrix α α ℂ)
  let W := Boundary.modulusMatrix t ℓ G
  let D := diagonalBlocks (fun i : Fin t => G.map (eval (a*ω^i.val)))
  have hP : IsUnit P := TensorTools.unit_tensor _ _ (matrix_unit t ht ω a hω ha) isUnit_one
  obtain ⟨hDu,hDp⟩ := p.diagonal_blocks t _ hG
  change IsUnit D at hDu
  change p.value D=_ at hDp
  have he : P*W=D*P := intertwine t ht ω a ℓ hℓ hℓt (root_modulus t ht ω a hω) G
  have hW : IsUnit W := by
    have hh : IsUnit (P*W) := by rw [he]; exact hDu.mul hP
    have hd := (Matrix.isUnit_iff_isUnit_det _).mp hh
    rw [Matrix.det_mul] at hd
    exact (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp (isUnit_iff_ne_zero.mp hd)).2)
  refine ⟨hW,?_⟩
  have hconj : P*W*P⁻¹=D := by
    rw [he,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP),mul_one]
  have hprice := p.le_conjugate P W hP hW
  rw [hconj,hDp] at hprice
  have hp : p.value P=(Fintype.card α:ℝ)*p.value (matrix t ω a) := by
    rw [p.tensor _ _ (matrix_unit t ht ω a hω ha) isUnit_one,p.one,mul_zero,add_zero]
  rw [hp] at hprice
  have hv := matrix_price p j ω a hω ha
  have hv' := mul_le_mul_of_nonneg_left hv (show (0:ℝ)≤Fintype.card α by positivity)
  change p.value W≤_
  dsimp only [t] at hprice
  nlinarith only [hprice,hv']

end ExactFourier.RootEvaluation

end

section
namespace ExactFourier.RootEvaluation

theorem exists_dilation (t : ℕ) (ω : ℂ) (hω : ω≠0) (E : Finset ℂ) :
    ∃ a : ℂ, a≠0 ∧ ∀ i : Fin t, a*ω^i.val ∉ E := by
  classical
  let F : Finset ℂ := insert 0 (Finset.univ.biUnion (fun i : Fin t => E.image (fun s => s/ω^i.val)))
  obtain ⟨a,ha⟩ := F.exists_notMem
  refine ⟨a,?_,?_⟩
  · intro he
    apply ha
    simp [F,he]
  · intro i hi
    apply ha
    apply Finset.mem_insert_of_mem
    apply Finset.mem_biUnion.mpr
    refine ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨a*ω^i.val,hi,?_⟩⟩
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ hω)

end ExactFourier.RootEvaluation

end

section
namespace ExactFourier
open Filter Topology

theorem exists_dyadic_between (b : ℕ) (hb : 0<b) : ∃ j : ℕ, b≤2^j ∧ 2^j≤2*b := by
  refine ⟨Nat.log 2 b+1,(Nat.lt_pow_succ_log_self (by decide : 1<2) b).le,?_⟩
  have hh := Nat.pow_log_le_self 2 (Nat.ne_of_gt hb)
  rw [pow_succ]
  omega

theorem fixed_price_of_dyadic_boundary (x y C : ℝ) (hC : 0≤C)
    (h : ∀ k j : ℕ, 0<k →
      (2^j:ℝ)*k*(x-y) ≤ C*((2^j:ℝ)*Real.log (2*2^j)+(k+1:ℝ)^6)) : x≤y := by
  have he (m : ℕ) : x-y ≤ (2*C)*boundaryError m := by
    let b : ℕ := (m+2)^8
    have hb : 0<b := by dsimp [b]; positivity
    obtain ⟨j,hlo,hhi⟩ := exists_dyadic_between b hb
    let T : ℕ := 2^j
    have hTr : 0<(T:ℝ) := by exact_mod_cast (pow_pos (by decide : 0<2) j)
    have hbr : (b:ℝ)=((m:ℝ)+2)^8 := by dsimp [b]; push_cast; rfl
    have hk : 0<(m:ℝ)+1 := by positivity
    have hb1 : (1:ℝ)≤b := by exact_mod_cast (hb : 1≤b)
    have hloR : (b:ℝ)≤T := by exact_mod_cast hlo
    have hhiR : (T:ℝ)≤2*b := by exact_mod_cast hhi
    have hln : Real.log (2*(T:ℝ)) ≤ 2*Real.log (2*b) := by
      have harg : 2*(T:ℝ)≤(2*(b:ℝ))^2 := by nlinarith
      have hh := Real.log_le_log (by positivity : (0:ℝ)<2*T) harg
      simpa only [Real.log_pow,Nat.cast_ofNat] using hh
    have hln0 : 0≤Real.log (2*(b:ℝ)) := Real.log_nonneg (by linarith)
    have hr : ((m:ℝ)+2)^6 / ((T:ℝ)*((m:ℝ)+1)) ≤
        ((m:ℝ)+2)^6 / ((b:ℝ)*((m:ℝ)+1)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right hloR hk.le
    have hlog : Real.log (2*(T:ℝ))/((m:ℝ)+1) ≤
        2*Real.log (2*(b:ℝ))/((m:ℝ)+1) := by exact div_le_div_of_nonneg_right hln hk.le
    have herr : Real.log (2*(T:ℝ))/((m:ℝ)+1)+
        ((m:ℝ)+2)^6/((T:ℝ)*((m:ℝ)+1)) ≤2*boundaryError m := by
      have hfrac : 0≤((m:ℝ)+2)^6/((b:ℝ)*((m:ℝ)+1)) := by positivity
      dsimp only [boundaryError]
      rw [← hbr]
      rw [mul_div_assoc] at hlog
      nlinarith only [hr,hlog,hfrac]
    have hh := h (m+1) j (by omega)
    have hTR : (2^j:ℝ)=(T:ℝ) := by dsimp [T]; norm_cast
    rw [hTR] at hh
    push_cast at hh
    have hnorm : x-y ≤ C*(Real.log (2*(T:ℝ))/((m:ℝ)+1)+
        ((m:ℝ)+2)^6/((T:ℝ)*((m:ℝ)+1))) := by
      have hn : x-y ≤ (C*((T:ℝ)*Real.log (2*T)+((m:ℝ)+2)^6))/((T:ℝ)*((m:ℝ)+1)) :=
        (le_div_iff₀ (mul_pos hTr hk)).mpr (by nlinarith only [hh])
      convert hn using 1 ; field_simp
    calc
      x-y ≤ _ := hnorm
      _ ≤ C*(2*boundaryError m) := mul_le_mul_of_nonneg_left herr hC
      _ = (2*C)*boundaryError m := by ring
  have hh := ge_of_tendsto (boundaryError_tendsto.const_mul (2*C)) (Filter.Eventually.of_forall he)
  have : x-y≤0 := by simpa using hh
  linarith

end ExactFourier

end

section
namespace ExactFourier.MatrixPrice
open TensorAxis Polynomial CoefficientTime
open scoped BigOperators
variable {α : Type} [Fintype α] [DecidableEq α]

theorem specialize_polynomial_zero (p : MatrixPrice) (G : Matrix α α (Polynomial ℂ))
    (hG0 : IsUnit (G.map (eval 0))) (E : Finset ℂ) (C0 : ℝ)
    (hG : ∀ s : ℂ, s∉E → IsUnit (G.map (eval s)) ∧ p.value (G.map (eval s))≤C0) :
    p.value (G.map (eval 0))≤C0 := by
  classical
  obtain ⟨s,hs⟩ := E.exists_notMem
  have hC0 : 0≤C0 := (p.nonneg _ (hG s hs).1).trans (hG s hs).2
  by_cases hn : Fintype.card α=0
  · have : IsEmpty α := Fintype.card_eq_zero_iff.mp hn
    have he : G.map (eval 0)=1 := by ext i; exact isEmptyElim i
    rw [he,p.one]
    exact hC0
  have hcoeff : (fun f : Polynomial ℂ => f.coeff 0)=evalRingHom 0 := by
    funext f; exact coeff_zero_eq_eval_zero f
  have hGu0 : IsUnit (G.map (fun f => f.coeff 0)) := by
    rw [hcoeff,coe_evalRingHom]; exact hG0
  obtain ⟨CB,hCB,hboundary⟩ := Boundary.exists_boundary_bound p G hGu0
  let C : ℝ := CB+52/Real.log 2
  have hC : 0≤C := by dsimp [C]; positivity
  apply fixed_price_of_dyadic_boundary (p.value (G.map (eval 0))) C0
    (C*Fintype.card α) (by positivity)
  intro k j hk
  let t : ℕ := 2^j
  have ht : 0<t := by dsimp [t]; positivity
  let ω := zeta t
  have hω : IsPrimitiveRoot ω t := Complex.isPrimitiveRoot_exp _ (Nat.ne_of_gt ht)
  obtain ⟨a,ha,had⟩ := RootEvaluation.exists_dilation t ω (hω.ne_zero (Nat.ne_of_gt ht)) E
  let ℓ : Polynomial ℂ := X^t-Polynomial.C (a^t)
  have hℓ : ℓ.Monic := monic_X_pow_sub_C _ (Nat.ne_of_gt ht)
  have hℓt : ℓ.natDegree=t := natDegree_X_pow_sub_C
  have hℓ0 : ℓ.coeff 0≠0 := by simp [ℓ,coeff_zero_eq_eval_zero,Nat.ne_of_gt ht,ha]
  have hmap (s : ℂ) : (power G k).map (eval s)=power (G.map (eval s)) k := by
    rw [← coe_evalRingHom]
    exact map_power (evalRingHom s) G k
  have hroots (i : Fin t) : IsUnit ((power G k).map (eval (a*ω^i.val))) := by
    rw [hmap]; exact unit_power _ (hG _ (had i)).1 k
  obtain ⟨hWu,hupper⟩ := RootEvaluation.modulus_upper p j ω a hω ha (power G k) hroots
  have hblocks : (∑ i : Fin t,p.value ((power G k).map (eval (a*ω^i.val))))≤
      (t:ℝ)*Fintype.card (Fibers α k)*C0 := by
    calc
      _ ≤ ∑ i : Fin t,(Fintype.card (Fibers α k):ℝ)*C0 := by
        apply Finset.sum_le_sum
        intro i hi
        rw [hmap,price_power p _ (hG _ (had i)).1]
        exact mul_le_mul_of_nonneg_left (hG _ (had i)).2 (by positivity)
      _ = _ := by simp; ring
  have hb := hboundary k t hk ht ℓ hℓ hℓt hℓ0 hWu
  have hconst : (Boundary.seriesMatrix (power G k)).map PowerSeries.constantCoeff=
      power (G.map (eval 0)) k := by
    have he : (Boundary.seriesMatrix (power G k)).map PowerSeries.constantCoeff=
        (power G k).map (eval 0) := by ext i l; simp [coeff_zero_eq_eval_zero]
    rw [he,hmap]
  have hlow := p.trunc_lower_bound t (Boundary.seriesMatrix (power G k))
    (by rw [hconst]; exact unit_power _ hG0 k)
  rw [hconst,price_power p _ hG0,← Boundary.timeMatrix_eq_trunc] at hlow
  rw [card_space] at hupper
  push_cast at hupper
  have hN : 0<(Fintype.card α:ℝ)^k := pow_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) k
  have herror : (t:ℝ)*Fintype.card (Fibers α k)*(p.value (G.map (eval 0))-C0)≤
      C*(Fintype.card α:ℝ)^k*((t:ℝ)*Real.log (2*t)+(k+1:ℝ)^6) := by
    have hb' := (abs_le.mp hb).1
    have hextra : 0≤(52/Real.log 2)*(Fintype.card α:ℝ)^k*(k+1:ℝ)^6 := by positivity
    dsimp only [ℓ,t] at hb' hblocks hlow ⊢
    push_cast at hb' hblocks hlow ⊢
    dsimp only [C]
    simp only [div_eq_mul_inv] at hupper hextra ⊢
    nlinarith only [hb',hupper,hlow,hblocks,hextra]
  have hrel : (Fintype.card (Fibers α k):ℝ)*Fintype.card α=(k:ℝ)*(Fintype.card α:ℝ)^k := by
    have hh := Triangular.calls_card_relation (β := α) k
    change Fintype.card (Fibers α k)*Fintype.card α=k*Fintype.card (Space α k) at hh
    rw [card_space] at hh
    exact_mod_cast hh
  have hm := mul_le_mul_of_nonneg_right herror (Nat.cast_nonneg (Fintype.card α) : (0:ℝ)≤_)
  apply (mul_le_mul_iff_right₀ hN).mp
  have ha := congrArg (fun v : ℝ => (t:ℝ)*v*(p.value (G.map (eval 0))-C0)) hrel
  dsimp only [t] at hm ha
  push_cast at hm ha
  nlinarith only [hm,ha]

end ExactFourier.MatrixPrice

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.RationalClearing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
noncomputable section
namespace ExactFourier.MatrixPrice
open Polynomial
variable {α : Type} [Fintype α] [DecidableEq α]

theorem cayley_tangent (p : MatrixPrice) (Q : Matrix α α (Polynomial ℂ))
    (E : Finset ℂ) (C0 : ℝ)
    (hQ : ∀ s : ℂ,s∉E → IsUnit (1+s•Q.map (eval s)) ∧ p.value (1+s•Q.map (eval s))≤C0)
    (t : ℂ) (hp : IsUnit (1+t•Q.map (eval 0))) (hm : IsUnit (1-t•Q.map (eval 0))) :
    p.value (cayley (Q.map (eval 0)) t)≤C0+2*Fintype.card α := by
  classical
  let P : Matrix α α (Polynomial ℂ) := 1+Polynomial.C t•Q
  let M : Matrix α α (Polynomial ℂ) := 1-Polynomial.C t•Q
  have hP (s : ℂ) : P.map (eval s)=1+t•Q.map (eval s) := by
    change P.map (evalRingHom s)=_
    dsimp only [P]
    rw [Matrix.map_add _ (map_add (evalRingHom s)),CellPoly.map_smul]
    simp
  have hM (s : ℂ) : M.map (eval s)=1-t•Q.map (eval s) := by
    change M.map (evalRingHom s)=_
    dsimp only [M]
    rw [Matrix.map_sub _ (map_sub (evalRingHom s)),CellPoly.map_smul]
    simp
  have hp0 : IsUnit (P.map (eval 0)) := by rw [hP]; exact hp
  have hm0 : IsUnit (M.map (eval 0)) := by rw [hM]; exact hm
  have hpd := det_ne_zero_of_eval_unit P 0 hp0
  have hmd := det_ne_zero_of_eval_unit M 0 hm0
  let G : Matrix α α (Polynomial ℂ) := P*M.adjugate
  have he (s : ℂ) (hmu : IsUnit (1-t•Q.map (eval s))) :
      G.map (eval s)=(1-t•Q.map (eval s)).det•cayley (Q.map (eval s)) t := by
    change G.map (evalRingHom s)=_
    dsimp only [G]
    rw [Matrix.map_mul]
    have hh := RingHom.map_adjugate (evalRingHom s) M
    change (M.adjugate).map (evalRingHom s)=(M.map (evalRingHom s)).adjugate at hh
    rw [hh]
    change P.map (eval s)*(M.map (eval s)).adjugate=_
    rw [hP,hM,CellPoly.adjugate_eq_det_smul_inv _ hmu,Matrix.mul_smul]
    rfl
  have hc0 := cayley_unit (Q.map (eval 0)) t hp hm
  have hd0 : (1-t•Q.map (eval 0)).det≠0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hm)
  have hg0 : IsUnit (G.map (eval 0)) := by rw [he 0 hm]; exact scalar_unit _ hc0 _ hd0
  have hprice0 : p.value (G.map (eval 0))=p.value (cayley (Q.map (eval 0)) t) := by
    rw [he 0 hm,p.scalar _ hc0 _ hd0]
  rw [← hprice0]
  apply p.specialize_polynomial_zero G hg0 (E∪P.det.roots.toFinset∪M.det.roots.toFinset∪{0,t,-t})
    (C0+2*Fintype.card α)
  intro s hs
  have hse : s∉E := by intro h; apply hs; simp [h]
  have hsp : s∉P.det.roots.toFinset := by intro h; apply hs; simp [h]
  have hsm : s∉M.det.roots.toFinset := by intro h; apply hs; simp [h]
  have hs0 : s≠0 := by intro h; apply hs; simp [h]
  have hst : s-t≠0 := by intro h; apply hs; simp [sub_eq_zero.mp h]
  have hst' : s+t≠0 := by intro h; apply hs; simp [eq_neg_of_add_eq_zero_left h]
  have hpu : IsUnit (1+t•Q.map (eval s)) := by
    rw [← hP]; exact unit_eval_of_not_mem_roots P hpd s hsp
  have hmu : IsUnit (1-t•Q.map (eval s)) := by
    rw [← hM]; exact unit_eval_of_not_mem_roots M hmd s hsm
  have hcu := cayley_unit (Q.map (eval s)) t hpu hmu
  have hd : (1-t•Q.map (eval s)).det≠0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hmu)
  obtain ⟨hku,hkp⟩ := hQ s hse
  rw [he s hmu]
  refine ⟨scalar_unit _ hcu _ hd,?_⟩
  rw [p.scalar _ hcu _ hd]
  exact (p.cayley_feedback (Q.map (eval s)) s t hs0 hst' hst hku hpu hmu).trans (add_le_add hkp le_rfl)

end ExactFourier.MatrixPrice

end
end

section
noncomputable section
namespace ExactFourier.CayleyLimit
open Polynomial
variable {α : Type} [Fintype α] [DecidableEq α]

theorem denominator_factor (a : α → ℂ) (i : α) (hi : a i≠0) :
    denominator a=(X-Polynomial.C (a i))*except a i := by
  exact (Finset.mul_prod_erase _ _ (by simp [active,hi])).symm

theorem denominator_zero
    {α : Type} [Fintype α] [DecidableEq α] (a : α → ℂ) : (denominator a).eval 0≠0 := by
  rw [denominator,Polynomial.eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  have h : a i≠0 := (Finset.mem_filter.mp hi).2
  simpa using neg_ne_zero.mpr h

theorem numerator_zero (a : α → ℂ) (i : α) :
    (numerator a i).eval 0=(denominator a).eval 0*sign a i := by
  by_cases hi : a i=0
  · simp [numerator,sign,hi]
  · rw [numerator,ite_eq_right hi,denominator_factor a i hi]
    simp [sign,hi]

theorem numerator_identity (a : α → ℂ) (i : α) (s : ℂ) (hs : s≠0) :
    (numerator a i).eval s*(1-s⁻¹*a i)=(denominator a).eval s*(1+s⁻¹*a i) := by
  by_cases hi : a i=0
  · simp [numerator,hi]
  · rw [numerator,ite_eq_right hi,denominator_factor a i hi]
    simp only [eval_mul,eval_add,eval_sub,eval_X,eval_C]
    field_simp


theorem eval_polynomial (U : Matrix α α ℂ) (a : α → ℂ) (s : ℂ) :
    (polynomial U a).map (evalRingHom s)=Similarity.conj U (Matrix.diagonal (fun i=>(numerator a i).eval s)) := by
  have hc (V : Matrix α α ℂ) : (V.map Polynomial.C).map (evalRingHom s)=V := by ext i j; simp
  rw [polynomial,Matrix.map_mul,Matrix.map_mul,hc,hc]
  have hd : (Matrix.diagonal (numerator a)).map (evalRingHom s)=Matrix.diagonal (fun i=>(numerator a i).eval s) := by
    ext i j; by_cases h : i=j <;> simp [Matrix.diagonal,h]
  rw [hd]; rfl

theorem eval_zero (U : Matrix α α ℂ) (a : α → ℂ) :
    (polynomial U a).map (evalRingHom 0)=(denominator a).eval 0•Similarity.conj U (Matrix.diagonal (sign a)) := by
  rw [eval_polynomial]
  simp_rw [numerator_zero]
  rw [← Similarity.smul]
  congr 1
  ext i j; by_cases h : i=j <;> simp [Matrix.diagonal,h]

theorem eval_as_cayley (U : Matrix α α ℂ) (hU : IsUnit U) (a : α → ℂ)
    (s : ℂ) (hs : s≠0)
    (hm : IsUnit (1-s⁻¹•Similarity.conj U (Matrix.diagonal a))) :
    (polynomial U a).map (evalRingHom s)=(denominator a).eval s•
      MatrixPrice.cayley (Similarity.conj U (Matrix.diagonal a)) s⁻¹ := by
  apply hm.mul_right_cancel
  rw [eval_polynomial,Similarity.diagonal_linear_sub U hU,Similarity.mul U _ _ hU]
  rw [MatrixPrice.cayley,Matrix.smul_mul,← Similarity.diagonal_linear_sub U hU,Matrix.nonsing_inv_mul_cancel_right _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hm),
    Similarity.diagonal_linear U hU,← Similarity.smul]
  congr 1
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i=j
  · subst j; simpa using numerator_identity a i s hs
  · simp [Matrix.diagonal,h]

theorem generic_units (U : Matrix α α ℂ) (hU : IsUnit U) (a : α → ℂ)
    (s : ℂ) (hs : s∉bad a) : s≠0 ∧ (denominator a).eval s≠0 ∧
    IsUnit (1+s⁻¹•Similarity.conj U (Matrix.diagonal a)) ∧
    IsUnit (1-s⁻¹•Similarity.conj U (Matrix.diagonal a)) := by
  classical
  have hs0 : s≠0 := by intro h; exact hs (by simp [bad,h])
  have hspos (i : α) : s≠a i := by intro h; exact hs (by simp [bad,h])
  have hsneg (i : α) : s≠-a i := by intro h; exact hs (by simp [bad,h])
  have hq : (denominator a).eval s≠0 := by
    rw [denominator,Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => by simpa using sub_ne_zero.mpr (hspos i))
  have hp (i : α) : 1+s⁻¹*a i≠0 := by
    intro hh
    have he : s+a i=0 := by field_simp [hs0] at hh; simpa using hh
    exact hsneg i (eq_neg_of_add_eq_zero_left he)
  have hm (i : α) : 1-s⁻¹*a i≠0 := by
    intro hh
    have he : s-a i=0 := by field_simp [hs0] at hh; simpa using hh
    exact hspos i (sub_eq_zero.mp he)
  refine ⟨hs0,hq,?_,?_⟩
  · rw [Similarity.diagonal_linear U hU]
    exact Similarity.unit _ _ hU (Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr (fun i=>isUnit_iff_ne_zero.mpr (hp i))))
  · rw [Similarity.diagonal_linear_sub U hU]
    exact Similarity.unit _ _ hU (Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr (fun i=>isUnit_iff_ne_zero.mpr (hm i))))

/-- The second specialization; no priced use of the diagonalizing basis is made. -/
theorem price (p : MatrixPrice) (U : Matrix α α ℂ) (hU : IsUnit U) (a : α → ℂ)
    (C0 : ℝ)
    (hp : ∀ t : ℂ,IsUnit (1+t•Similarity.conj U (Matrix.diagonal a)) →
      IsUnit (1-t•Similarity.conj U (Matrix.diagonal a)) →
      p.value (MatrixPrice.cayley (Similarity.conj U (Matrix.diagonal a)) t)≤C0) :
    p.value (Similarity.conj U (Matrix.diagonal (sign a)))≤C0 := by
  have hR : IsUnit (Similarity.conj U (Matrix.diagonal (sign a))) := by
    apply Similarity.unit _ _ hU
    apply Matrix.isUnit_diagonal.mpr
    apply Pi.isUnit_iff.mpr
    intro i
    simp only [sign]
    split_ifs <;> simp
  have hG0 : IsUnit ((polynomial U a).map (evalRingHom 0)) := by
    rw [eval_zero]; exact MatrixPrice.scalar_unit _ hR _ (denominator_zero a)
  have he0 : p.value ((polynomial U a).map (evalRingHom 0))=p.value (Similarity.conj U (Matrix.diagonal (sign a))) := by
    rw [eval_zero,p.scalar _ hR _ (denominator_zero a)]
  rw [← he0]
  apply p.specialize_polynomial_zero (polynomial U a) hG0 (bad a) C0
  intro s hs
  obtain ⟨hs0,hds,hpu,hmu⟩ := generic_units U hU a s hs
  have hcu := MatrixPrice.cayley_unit _ _ hpu hmu
  change IsUnit ((polynomial U a).map (evalRingHom s)) ∧ p.value ((polynomial U a).map (evalRingHom s))≤C0
  rw [eval_as_cayley U hU a s hs0 hmu]
  exact ⟨MatrixPrice.scalar_unit _ hcu _ hds,by rw [p.scalar _ hcu _ hds]; exact hp s⁻¹ hpu hmu⟩

end ExactFourier.CayleyLimit

end
end

section
noncomputable section
namespace ExactFourier.CayleyLimit
variable {α : Type} [Fintype α] [DecidableEq α]

theorem sign_square (a : α → ℂ) : Matrix.diagonal (sign a)*Matrix.diagonal (sign a)=(1 : Matrix α α ℂ) := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i=j
  · subst j; simp [sign]; split_ifs <;> norm_num
  · simp [Matrix.diagonal,h]

theorem reflection_square (U : Matrix α α ℂ) (hU : IsUnit U) (a : α → ℂ) :
    Similarity.conj U (Matrix.diagonal (sign a))*Similarity.conj U (Matrix.diagonal (sign a))=1 := by
  rw [Similarity.mul U _ _ hU,sign_square,Similarity.one U hU]

theorem killed_sum (U : Matrix α α ℂ) (hU : IsUnit U) (a : α → ℂ) :
    Similarity.conj U (Matrix.diagonal a)*(1+Similarity.conj U (Matrix.diagonal (sign a)))=0 := by
  rw [← Similarity.one U hU,← Similarity.add,Similarity.mul U _ _ hU]
  rw [mul_add,mul_one,Matrix.diagonal_mul_diagonal]
  have hh : Matrix.diagonal a+Matrix.diagonal (fun i=>a i*sign a i)=0 := by
    ext i j
    by_cases h : i=j
    · subst j; simp [sign]; split_ifs <;> simp_all
    · simp [Matrix.diagonal,h]
  rw [hh,Similarity.zero]

theorem difference_factor (U : Matrix α α ℂ) (hU : IsUnit U) (a : α → ℂ) :
    1-Similarity.conj U (Matrix.diagonal (sign a))=
      Similarity.conj U (Matrix.diagonal a)*Similarity.conj U (Matrix.diagonal (reciprocal a)) := by
  rw [Similarity.mul U _ _ hU,← Similarity.one U hU,← Similarity.sub]
  congr 1
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i=j
  · subst j
    by_cases hi : a i=0 <;> simp [sign,reciprocal,hi]
    field_simp
    ring
  · simp [Matrix.diagonal,h]

theorem reflection_symm (U : Matrix α α ℂ) (hi : U⁻¹=U.transpose) (a : α → ℂ) :
    (Similarity.conj U (Matrix.diagonal (sign a))).IsSymm := by
  change (Similarity.conj U (Matrix.diagonal (sign a))).transpose=_
  simp [Similarity.conj,hi,Matrix.transpose_mul,mul_assoc]

end ExactFourier.CayleyLimit

end
end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.SparseSpectral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
noncomputable section
namespace ExactFourier.SparseReflection
variable {α : Type} [Fintype α] [DecidableEq α]

/-- Algebraic certificate for the real orthogonal reflection in the kernel, together
with its uniform sparse price.  Both annihilator equations are retained. -/
theorem spectral_price (p : MatrixPrice) (A : Matrix α α ℝ) (hA : A.IsSymm)
    (d : α → ℂ) (L : List (PairTerm α))
    (hL : RealMatrix.complex A=Matrix.diagonal d+(L.map PairTerm.direction).sum) :
    ∃ R T : Matrix α α ℂ,R*R=1 ∧ R.IsSymm ∧
      RealMatrix.complex A*(1+R)=0 ∧ 1-R=RealMatrix.complex A*T ∧
      p.value R≤(3:ℝ)/2*L.length+2*Fintype.card α := by
  obtain ⟨U,a,hU,hi,he⟩ := RealMatrix.diagonalization A hA
  let V := RealMatrix.complex U
  let b : α → ℂ := fun i => (a i : ℂ)
  have hV : IsUnit V := RealMatrix.unit U hU
  have hec : RealMatrix.complex A=Similarity.conj V (Matrix.diagonal b) := by
    rw [he,RealMatrix.map_mul,RealMatrix.map_mul,RealMatrix.map_diagonal,RealMatrix.inv U hU]
    rfl
  have hiv : V⁻¹=V.transpose := by rw [← RealMatrix.inv U hU,hi,RealMatrix.map_transpose]
  let R := Similarity.conj V (Matrix.diagonal (CayleyLimit.sign b))
  refine ⟨R,Similarity.conj V (Matrix.diagonal (CayleyLimit.reciprocal b)),
    CayleyLimit.reflection_square V hV b,CayleyLimit.reflection_symm V hiv b,?_,?_,?_⟩
  · rw [hec]; exact CayleyLimit.killed_sum V hV b
  · rw [hec]; exact CayleyLimit.difference_factor V hV b
  · apply CayleyLimit.price p V hV b
    intro t hp hm
    obtain ⟨Q,E,hQ0,hQ⟩ := exists_tangent p d L
    have heQ : Q.map (Polynomial.eval 0)=Similarity.conj V (Matrix.diagonal b) := by
      rw [← hec,hL]; exact hQ0
    rw [← heQ] at hp hm ⊢
    exact p.cayley_tangent Q E ((3:ℝ)/2*L.length) hQ t hp hm

end ExactFourier.SparseReflection

end
end

section
noncomputable section
namespace ExactFourier.SparseReflection
variable {α : Type} [Fintype α] [LinearOrder α]

theorem terms_sum (A : Matrix α α ℂ) (hA : A.IsSymm) :
    ((terms A hA).map PairTerm.direction).sum=
      ∑ ij∈pairs A,(Matrix.single ij.1 ij.2 (A ij.1 ij.2)+Matrix.single ij.2 ij.1 (A ij.2 ij.1)) := by
  simp only [terms,List.map_map,Finset.sum_map_toList,Function.comp_def,term,PairTerm.direction]
  exact Finset.sum_attach (pairs A) (fun ij => (Matrix.single ij.1 ij.2 (A ij.1 ij.2)+Matrix.single ij.2 ij.1 (A ij.2 ij.1)))

theorem decomposition (A : Matrix α α ℂ) (hA : A.IsSymm) :
    A=Matrix.diagonal (fun i=>A i i)+((terms A hA).map PairTerm.direction).sum := by
  rw [terms_sum,Finset.sum_add_distrib]
  ext i j
  have hl : (∑ ij∈pairs A,Matrix.single ij.1 ij.2 (A ij.1 ij.2)) i j=
      if (i,j)∈pairs A then A i j else 0 := by
    simp only [Matrix.sum_apply,Matrix.single_apply,← Prod.mk.injEq,Prod.mk.eta]
    simp
  have hr : (∑ ij∈pairs A,Matrix.single ij.2 ij.1 (A ij.2 ij.1)) i j=
      if (j,i)∈pairs A then A i j else 0 := by
    simp only [Matrix.sum_apply,Matrix.single_apply,and_comm (b := _=j),← Prod.mk.injEq,Prod.mk.eta]
    simp
  simp only [Matrix.add_apply,hl,hr,mem_pairs]
  by_cases hij : i=j
  · subst j; simp
  · rcases lt_or_gt_of_ne hij with hlt|hlt
    · simp [hij,hlt,not_lt_of_ge hlt.le]
    · simp [hij,hlt,not_lt_of_ge hlt.le,hA.apply i j]

theorem twice_pairs_le (A : Matrix α α ℂ) (hA : A.IsSymm) : 2*(pairs A).card≤nnz A := by
  classical
  let e : (α×α) ≃ (α×α) := Equiv.prodComm α α
  have hd : Disjoint (pairs A) ((pairs A).map e.toEmbedding) := by
    apply Finset.disjoint_left.mpr
    intro ij hi hj
    obtain ⟨ji,hji,he⟩ := Finset.mem_map.mp hj
    subst ij
    have h1 := ((mem_pairs A _).mp hi).1
    have h2 := ((mem_pairs A _).mp hji).1
    exact not_lt_of_ge h2.le h1
  have hs : pairs A∪(pairs A).map e.toEmbedding⊆support A := by
    intro ij hij
    rcases Finset.mem_union.mp hij with h|h
    · exact (mem_support A ij).mpr ((mem_pairs A ij).mp h).2
    · obtain ⟨ji,hji,rfl⟩ := Finset.mem_map.mp h
      apply (mem_support A _).mpr
      change A ji.2 ji.1≠0
      rw [show A ji.2 ji.1=A ji.1 ji.2 from congrFun (congrFun hA ji.1) ji.2]
      exact ((mem_pairs A _).mp hji).2
  have hh := Finset.card_le_card hs
  rw [Finset.card_union_of_disjoint hd,Finset.card_map] at hh
  simpa [two_mul,nnz] using hh

end ExactFourier.SparseReflection

end
end

section
noncomputable section
namespace ExactFourier.SparseReflection
variable {α : Type} [Fintype α] [LinearOrder α]

/-- Uniform sparse reflection certificate, with supported unordered pairs counted exactly.
The annihilator identities characterize the reflection when A is real symmetric. -/
theorem exists_reflection (p : MatrixPrice) (A : Matrix α α ℂ) (hA : A.IsSymm)
    (hreal : ∀ i j,star (A i j)=A i j) :
    ∃ R T : Matrix α α ℂ,R*R=1 ∧ R.IsSymm ∧ A*(1+R)=0 ∧ 1-R=A*T ∧
      p.value R≤(3:ℝ)/2*(pairs A).card+2*Fintype.card α := by
  have hre := RealMatrix.complex_re A hreal
  obtain ⟨R,T,hR,hs,hp,hm,hc⟩ := spectral_price p (A.map Complex.re) (RealMatrix.re_symm A hA)
    (fun i=>A i i) (terms A hA) (by rw [hre]; exact decomposition A hA)
  rw [hre] at hp hm
  exact ⟨R,T,hR,hs,hp,hm,by simpa using hc⟩

theorem exists_reflection_nnz_oai (p : MatrixPrice) (A : Matrix α α ℂ) (hA : A.IsSymm)
    (hreal : ∀ i j,star (A i j)=A i j) :
    ∃ R T : Matrix α α ℂ,R*R=1 ∧ R.IsSymm ∧ A*(1+R)=0 ∧ 1-R=A*T ∧
      p.value R≤(3:ℝ)/4*nnz A+2*Fintype.card α := by
  obtain ⟨R,T,hR,hs,hp,hm,hc⟩ := exists_reflection p A hA hreal
  refine ⟨R,T,hR,hs,hp,hm,?_⟩
  have hh : (2:ℝ)*(pairs A).card≤nnz A := by exact_mod_cast twice_pairs_le A hA
  linarith

end ExactFourier.SparseReflection

end
end

end OAI
end

theorem OAI.ExactFourier.SparseReflection.exists_reflection_nnz : type_of% @OAI.ExactFourier.SparseReflection.exists_reflection_nnz_oai := @OAI.ExactFourier.SparseReflection.exists_reflection_nnz_oai

end

section -- e4d2ecec-8f3e-4570-8ba6-92b28aeb2a7e


section
-- module Solutions.OAIQW_ExactFourier.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. -/
section OAICompat434

end OAICompat434

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.PortMatrices
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

universe fourierU1 fourierU2

section
namespace ExactFourier
open scoped Kronecker

namespace Reindexed

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]



end Reindexed

end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.PivotAlgebra
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier.Pivot
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]



end ExactFourier.Pivot

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.PivotJoin
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier
namespace BasisExchange
variable {α : Type} [Fintype α] [DecidableEq α]









variable {ι : Type} [Fintype ι] [DecidableEq ι]





end BasisExchange
end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.MonomialTools
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier.MonomialMatrix
open scoped Kronecker
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem pow {A : Matrix α α ℂ} (hA : MonomialMatrix A) (n : ℕ) : MonomialMatrix (A^n) := by
  induction n with
  | zero => simpa using (one (ι := α))
  | succ n ih => simpa [pow_succ] using ih.mul hA



/-- A direct sum of signed monomials, indexed in (internal,block) order. -/
theorem blockDiagonal
    {α : Type} {β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (A : β → Matrix α α ℂ) (hA : ∀ b,MonomialMatrix (A b)) :
    MonomialMatrix (Matrix.blockDiagonal A) := by
  classical
  choose σ d hd ha using hA
  let e : Equiv.Perm (α×β) :=
    { toFun := fun x => (σ x.2 x.1,x.2)
      invFun := fun x => ((σ x.2).symm x.1,x.2)
      left_inv := by rintro ⟨a,b⟩; simp
      right_inv := by rintro ⟨a,b⟩; simp }
  refine ⟨e,fun j => d j.2 j.1,fun j => hd _ _,?_⟩
  rintro ⟨i,k⟩ ⟨j,l⟩
  by_cases hk : k=l
  · subst l
    simp [Matrix.blockDiagonal_apply,ha,e]
  · simp [Matrix.blockDiagonal_apply,e,hk]

end ExactFourier.MonomialMatrix

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.MultiWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
noncomputable section
namespace ExactFourier.Packing
variable {τ : Type} (D : τ→Type) [∀ t,Fintype (D t)] [∀ t,DecidableEq (D t)]
  (A : ∀ t,Matrix (D t) (D t) ℂ)

variable {D A} {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem pattern_word (t : τ) {H : Matrix (D t) (D t) ℂ} {k : ℕ}
    (h : PositiveGeneration.Pattern (A t) k H) :
    ∃ W : Word D A (D t),W.matrix=H ∧ W.calls=List.replicate k t := by
  induction h with
  | zero M hm => exact ⟨monoWord M hm,by simp,by simp⟩
  | @succ k H h M hm ih =>
    obtain ⟨W,hW,hcalls⟩ := ih
    refine ⟨W++callWord t (Function.Embedding.refl _)++monoWord M hm,?_,?_⟩
    · rw [Word.matrix_append,Word.matrix_append,matrix_monoWord,matrix_callWord,hW]
      have he : Embedded.matrix (Function.Embedding.refl (D t)) (A t)=A t := by
        ext i j
        exact Embedded.matrix_on (Function.Embedding.refl _) (A t) i j
      rw [he]
    · simp [hcalls,List.replicate_succ']

end ExactFourier.Packing

end
end

section
noncomputable section
namespace ExactFourier.Embedded
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]





theorem realize_active (e : β ↪ α) (f : β ↪ γ) (A : Matrix β β ℂ)
    (hcard : Fintype.card α≤Fintype.card γ) :
    ∃ g : α ↪ γ,matrix g (matrix e A)=matrix f A := by
  obtain ⟨g,hg⟩ := exists_completion e f hcard
  exact ⟨g,by rw [matrix_comp,hg]⟩

variable {π : Type} [Fintype π] [DecidableEq π]
 {δ ε : π→Type} [∀ p,Fintype (δ p)] [∀ p,Fintype (ε p)]
 [∀ p,DecidableEq (δ p)] [∀ p,DecidableEq (ε p)]



end ExactFourier.Embedded

end
end

section
noncomputable section
namespace ExactFourier.Packing

/-- Deleting only identity factors preserves a noncommutative product. -/
theorem prod_filter_map {X M : Type*} [Monoid M] (L : List X) (p : X→Prop)
    [DecidablePred p] (f : X→M) (hf : ∀ x∈L,¬p x → f x=1) :
    ((L.filter p).map f).prod=(L.map f).prod := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have ih' := ih (fun y hy=>hf y (List.mem_cons_of_mem _ hy))
    by_cases hp : p x
    · simp [hp,ih']
    · simp [hp,ih',hf x (by simp) hp]

/-- Physical slot padding retains every local program's exact multiplication order. -/
theorem ordered_padding {M : Type*} [Monoid M] {k T : ℕ} (time : Fin k→Fin T)
    (ht : StrictMono time) (f : Fin k→M) :
    (List.ofFn (Function.extend time f (fun _=>1))).prod=(List.ofFn f).prod := by
  classical
  let P : Fin T→Prop := fun t=>t∈Set.range time
  have hs : ((List.finRange T).filter P)=((List.finRange k).map time) := by
    have h₁ : ((List.finRange T).filter P).SortedLT :=
      ((List.sortedLT_finRange T).pairwise.filter _).sortedLT
    have h₂ : ((List.finRange k).map time).SortedLT := by
      apply List.Pairwise.sortedLT
      rw [List.pairwise_map]
      exact (List.sortedLT_finRange k).pairwise.imp (fun hab=>ht hab)
    apply h₁.eq_of_mem_iff h₂
    intro x
    simp [P,Set.mem_range,List.mem_map]
  let g := Function.extend time f (fun _=>1)
  rw [List.ofFn_eq_map,List.ofFn_eq_map]
  rw [← prod_filter_map (List.finRange T) P g]
  · rw [hs,List.map_map]
    congr 2
    funext x
    exact ht.injective.extend_apply f (fun _=>1) x
  · intro x hx hp
    exact Function.extend_apply' f (fun _=>1) x hp

end ExactFourier.Packing

end
end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.WordScheduling
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier
variable {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
 [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]



theorem reindex_sum
    {α : Type} {β : Type} {γ : Type} {δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] (e : α≃β) (f : γ≃δ) (M : Matrix α α ℂ) (N : Matrix γ γ ℂ) :
 Matrix.reindex (e.sumCongr f) (e.sumCongr f) (Matrix.fromBlocks M 0 0 N)=
 Matrix.fromBlocks (Matrix.reindex e e M) 0 0 (Matrix.reindex f f N) := by
 ext x y
 cases x <;> cases y <;> rfl

end ExactFourier

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.PiTensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
noncomputable section
namespace ExactFourier.Packing
variable {σ : Type} [Fintype σ] [DecidableEq σ]
 {E : σ→Type} [∀ s,Fintype (E s)] [∀ s,DecidableEq (E s)]

theorem inventory_tensor_sectors
    {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → Type} [(s : σ) → Fintype (E s)] [(s : σ) → DecidableEq (E s)] (k : σ→ℕ) (B : ∀ s,Matrix (E s) (E s) ℂ) :
 Matrix.kronecker (speciesInventory k B) (speciesInventory k B)=
   Matrix.reindex (sectorCoordinates k) (sectorCoordinates k) (sectorMatrix k B) := by
 classical
 ext ⟨⟨s,i,a⟩,⟨t,j,b⟩⟩ ⟨⟨s',i',a'⟩,⟨t',j',b'⟩⟩
 by_cases hs : s=s'
 · subst s'
   by_cases ht : t=t'
   · subst t'
     by_cases hi : i=i'
     · subst i'; by_cases hj : j=j'
       · subst j'; simp [speciesInventory,sectorMatrix,Matrix.reindex_apply,sectorCoordinates]
       · simp [speciesInventory,sectorMatrix,Matrix.reindex_apply,sectorCoordinates,hj]
     · simp [speciesInventory,sectorMatrix,Matrix.reindex_apply,sectorCoordinates,hi]
   · simp [speciesInventory,sectorMatrix,Matrix.reindex_apply,sectorCoordinates,
       Matrix.blockDiagonal'_apply,ht]
 · simp [speciesInventory,sectorMatrix,Matrix.reindex_apply,sectorCoordinates,
     Matrix.blockDiagonal'_apply,hs]

end ExactFourier.Packing

end
end

section
noncomputable section
namespace ExactFourier.Packing
variable {τ π ρ : Type} [Fintype π] [Fintype ρ] [DecidableEq π] [DecidableEq ρ]
  {D : τ→Type} [∀ t,Fintype (D t)] [∀ t,DecidableEq (D t)]
  {A : ∀ t,Matrix (D t) (D t) ℂ}

theorem color_cast_apply
    {τ : Type} {D : τ → Type} [(t : τ) → Fintype (D t)] [(t : τ) → DecidableEq (D t)] {A : (t : τ) → Matrix (D t) (D t) ℂ} {i j : τ} (h : i=j) (a b : D i) :
    A j (cast (congrArg D h) a) (cast (congrArg D h) b)=A i a b := by cases h; rfl

theorem coloredBlock_on
    {τ : Type} {π : Type} {ρ : Type} [Fintype π] [Fintype ρ] [DecidableEq π] [DecidableEq ρ] {D : τ → Type} [(t : τ) → Fintype (D t)] [(t : τ) → DecidableEq (D t)] {A : (t : τ) → Matrix (D t) (D t) ℂ} (u : π→τ) (v : ρ→τ) (e : π≃ρ) (he : ∀ p,u p=v (e p))
    (x y : Σ p,D (u p)) :
    Matrix.blockDiagonal' (fun r=>A (v r)) (colorEquiv u v e he x) (colorEquiv u v e he y)=
      Matrix.blockDiagonal' (fun p=>A (u p)) x y := by
  rcases x with ⟨p,a⟩; rcases y with ⟨q,b⟩
  by_cases h : p=q
  · subst q
    change Matrix.blockDiagonal' (fun r=>A (v r))
      ⟨e p,cast (congrArg D (he p)) a⟩ ⟨e p,cast (congrArg D (he p)) b⟩=_
    rw [Matrix.blockDiagonal'_apply_eq,Matrix.blockDiagonal'_apply_eq]
    exact color_cast_apply (he p) a b
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
    apply Matrix.blockDiagonal'_apply_ne
    exact fun hp=>h (e.injective hp)

theorem coloredBlock_reindex (u : π→τ) (v : ρ→τ) (e : π≃ρ) (he : ∀ p,u p=v (e p)) :
    Matrix.reindex (colorEquiv u v e he) (colorEquiv u v e he)
      (Matrix.blockDiagonal' (fun p=>A (u p)))=Matrix.blockDiagonal' (fun r=>A (v r)) := by
  ext x y
  obtain ⟨x,rfl⟩ := (colorEquiv u v e he).surjective x
  obtain ⟨y,rfl⟩ := (colorEquiv u v e he).surjective y
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  exact (coloredBlock_on u v e he x y).symm

/-- Equal multiplicities give an exact color-preserving matching of call blocks. -/
theorem exists_colorEquiv
    {τ : Type} {π : Type} {ρ : Type} [Fintype π] [Fintype ρ] [DecidableEq π] [DecidableEq ρ] [Fintype τ] [DecidableEq τ] (u : π→τ) (v : ρ→τ)
    (h : ∀ t,Fintype.card {p // u p=t}=Fintype.card {r // v r=t}) :
    ∃ e : π≃ρ,∀ p,u p=v (e p) := by
  let f := fun t=>Fintype.equivOfCardEq (h t)
  let e := (Equiv.sigmaFiberEquiv u).symm.trans
    ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv v))
  refine ⟨e,?_⟩
  intro p
  exact (f (u p) ⟨p,rfl⟩).property.symm

end ExactFourier.Packing

end
end

section
noncomputable section
namespace ExactFourier.Packing
variable {τ : Type} [Fintype τ] [DecidableEq τ] {D : τ→Type} [∀ t,Fintype (D t)] [∀ t,DecidableEq (D t)]
  {A : ∀ t,Matrix (D t) (D t) ℂ}

variable {α : Type} [Fintype α] [DecidableEq α]

theorem Step.monoPart_monomial
    {τ : Type} [Fintype τ] [DecidableEq τ] {D : τ → Type} [(t : τ) → Fintype (D t)] [(t : τ) → DecidableEq (D t)] {A : (t : τ) → Matrix (D t) (D t) ℂ} {α : Type} [Fintype α] [DecidableEq α] (s : Step D A α) : MonomialMatrix s.monoPart := by
  cases s with
  | mono M h => exact h
  | call t e => exact MonomialMatrix.one

theorem Step.decompose
    {τ : Type} [Fintype τ] [DecidableEq τ] {D : τ → Type} [(t : τ) → Fintype (D t)] [(t : τ) → DecidableEq (D t)] {A : (t : τ) → Matrix (D t) (D t) ℂ} {α : Type} [Fintype α] [DecidableEq α] (s : Step D A α) :
    s.matrix=s.monoPart*Embedded.matrix s.activeTuple (optionalMatrix A s.kind) := by
  cases s with
  | mono M hm =>
    let e : Empty ↪ α := ⟨Empty.elim,by intro a; exact a.elim⟩
    change M=M*Embedded.matrix e (1 : Matrix Empty Empty ℂ)
    rw [Embedded.matrix_one,mul_one]
  | call t e =>
    change Embedded.matrix e (A t)=1*Embedded.matrix e (A t)
    rw [one_mul]

variable {π : Type} [Fintype π] [DecidableEq π]

theorem activeEquiv_on (u : π→Option τ) (x y : Σ c : CallIndex u,D c.1) :
    Matrix.blockDiagonal' (fun p=>optionalMatrix A (u p)) (activeEquiv u x) (activeEquiv u y)=
      Matrix.blockDiagonal' (fun c : CallIndex u=>A c.1) x y := by
  rcases x with ⟨⟨i,p,hp⟩,a⟩; rcases y with ⟨⟨j,q,hq⟩,b⟩
  by_cases hpq : p=q
  · subst q
    have hij : i=j := Option.some.inj (hp.symm.trans hq)
    subst j
    change Matrix.blockDiagonal' _ ⟨p,_⟩ ⟨p,_⟩=_
    rw [Matrix.blockDiagonal'_apply_eq,Matrix.blockDiagonal'_apply_eq]
    exact color_cast_apply (A := optionalMatrix A) hp.symm a b
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ (show (⟨i,p,hp⟩ : CallIndex u)≠⟨j,q,hq⟩ from
        fun h=>hpq (congrArg (fun c : CallIndex u=>c.2.1) h))]
    exact Matrix.blockDiagonal'_apply_ne _ _ _ hpq

theorem activeEquiv_reindex (u : π→Option τ) :
    Matrix.reindex (activeEquiv (D := D) u) (activeEquiv u)
      (Matrix.blockDiagonal' (fun c : CallIndex u=>A c.1))=
      Matrix.blockDiagonal' (fun p=>optionalMatrix A (u p)) := by
  ext x y
  obtain ⟨x,rfl⟩ := (activeEquiv (D := D) u).surjective x
  obtain ⟨y,rfl⟩ := (activeEquiv (D := D) u).surjective y
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  exact (activeEquiv_on u x y).symm

end ExactFourier.Packing

end
end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.SlotAssembly
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
noncomputable section
namespace ExactFourier.Packing
variable {τ : Type} [Fintype τ] [DecidableEq τ]
 {D : τ→Type} [∀ t,Fintype (D t)] [∀ t,DecidableEq (D t)]
 {A : ∀ t,Matrix (D t) (D t) ℂ}
 {π : Type} [Fintype π] [DecidableEq π]
 {β : π→Type} [∀ p,Fintype (β p)] [∀ p,DecidableEq (β p)]

theorem layer_decompose (S : ∀ p,Step D A (β p)) :
    Matrix.blockDiagonal' (fun p=>(S p).matrix)=
      Matrix.blockDiagonal' (fun p=>(S p).monoPart)*
      Embedded.matrix (Embedded.sigmaEmbed (fun p=>(S p).activeTuple))
        (Matrix.blockDiagonal' (fun p=>optionalMatrix A (S p).kind)) := by
  rw [Embedded.matrix_sigmaEmbed,← Matrix.blockDiagonal'_mul]
  congr 1
  funext p
  exact (S p).decompose

theorem gather_active (k : τ→ℕ) (S : ∀ p,Step D A (β p))
    (hc : ∀ t,Fintype.card {p // (S p).kind=some t}=k t) :
    ∃ e : ActiveSpace D k ↪ (Σ p,β p),
      Embedded.matrix e (inventoryMatrix (A := A) k)=
        Embedded.matrix (Embedded.sigmaEmbed (fun p=>(S p).activeTuple))
          (Matrix.blockDiagonal' (fun p=>optionalMatrix A (S p).kind)) := by
  let u := fun p=>(S p).kind
  let f := fun t=>Fintype.equivOfCardEq (show Fintype.card (Fin (k t))=Fintype.card {p // u p=some t} by simpa using (hc t).symm)
  let e : Inventory k≃CallIndex u := Equiv.sigmaCongrRight f
  let ce := colorEquiv (D := D) (fun i : Inventory k=>i.1) (fun i : CallIndex u=>i.1) e (fun _=>rfl)
  let ae := activeEquiv (D := D) u
  let se := Embedded.sigmaEmbed (fun p=>(S p).activeTuple)
  refine ⟨ce.toEmbedding.trans (ae.toEmbedding.trans se),?_⟩
  rw [← Embedded.matrix_comp,← Embedded.matrix_comp,Embedded.matrix_equiv,Embedded.matrix_equiv]
  have he : Matrix.reindex ce ce (inventoryMatrix (A := A) k)=
      Matrix.blockDiagonal' (fun i : CallIndex u=>A i.1) := coloredBlock_reindex _ _ e _
  rw [he,activeEquiv_reindex]

variable {ν : Type} [Fintype ν] [DecidableEq ν]

theorem embedded_inl {α γ : Type} [Fintype α] [Fintype γ] [DecidableEq α] [DecidableEq γ]
    (M : Matrix α α ℂ) : Embedded.matrix (Function.Embedding.inl : α↪α⊕γ) M=Matrix.fromBlocks M 0 0 1 := by
  ext i j
  cases i with
  | inl i => cases j with
    | inl j => exact Embedded.matrix_on Function.Embedding.inl M i j
    | inr j => rw [Embedded.matrix_off_col]; simp; rintro ⟨a,h⟩; cases h
  | inr i => rw [Embedded.matrix_off_row]; cases j <;> simp [Matrix.one_apply]; rintro ⟨a,h⟩; cases h

/-- One full slot, with spectators carrying arbitrary data, is exactly one J call. -/
theorem assemble_slot (k : τ→ℕ) (S : ∀ p,Step D A (β p))
    (hc : ∀ t,Fintype.card {p // (S p).kind=some t}=k t)
    (hw : Fintype.card (ActiveSpace D k ⊕ ν)≤Fintype.card (Σ p,β p)) :
    ∃ (M : Matrix (Σ p,β p) (Σ p,β p) ℂ) (e : ActiveSpace D k ⊕ ν ↪ (Σ p,β p)),
      MonomialMatrix M ∧ Matrix.blockDiagonal' (fun p=>(S p).matrix)=
        M*Embedded.matrix e (inventoryWithIdentity (A := A) (ν := ν) k) := by
  obtain ⟨f,hf⟩ := gather_active k S hc
  obtain ⟨g,hg⟩ := Embedded.realize_active Function.Embedding.inl f (inventoryMatrix (A := A) k) hw
  rw [embedded_inl] at hg
  refine ⟨Matrix.blockDiagonal' (fun p=>(S p).monoPart),g,
    MonomialMatrix.blockDiagonal' _ (fun p=>(S p).monoPart_monomial),?_⟩
  rw [layer_decompose,← hf]
  exact congrArg (Matrix.blockDiagonal' (fun p=>(S p).monoPart)*·) hg.symm

end ExactFourier.Packing

end
end
section
noncomputable section
namespace ExactFourier.Packing
variable {τ : Type} [Fintype τ] [DecidableEq τ]
 {D : τ→Type} [∀ t,Fintype (D t)] [∀ t,DecidableEq (D t)]
 {A : ∀ t,Matrix (D t) (D t) ℂ}

theorem speciesCoordinates_matrix
    {τ : Type} [Fintype τ] [DecidableEq τ] {D : τ → Type} [(t : τ) → Fintype (D t)] [(t : τ) → DecidableEq (D t)] {A : (t : τ) → Matrix (D t) (D t) ℂ} (k : τ→ℕ) (I : ℕ) :
 Matrix.reindex (speciesCoordinates (D := D) k I) (speciesCoordinates k I)
   (inventoryWithIdentity (A := A) (ν := Fin I) k)=
 speciesInventory (speciesCopies k I) (speciesMatrix (A := A)) := by
 ext ⟨s,i,a⟩ ⟨t,j,b⟩
 cases s with
 | none => cases t with
  | none => simp [Matrix.reindex_apply,speciesCoordinates,speciesInventory,speciesMatrix,
      inventoryWithIdentity,Matrix.one_apply]
  | some t => simp [Matrix.reindex_apply,speciesCoordinates,speciesInventory,speciesMatrix,
      inventoryWithIdentity,Matrix.blockDiagonal'_apply]
 | some s => cases t with
  | none => simp [Matrix.reindex_apply,speciesCoordinates,speciesInventory,speciesMatrix,
      inventoryWithIdentity,Matrix.blockDiagonal'_apply]
  | some t =>
   by_cases h : s=t
   · subst t; by_cases hij : i=j
     · subst j; simp [Matrix.reindex_apply,speciesCoordinates,speciesInventory,speciesMatrix,
        inventoryWithIdentity,inventoryMatrix]
     · simp [Matrix.reindex_apply,speciesCoordinates,speciesInventory,speciesMatrix,
        inventoryWithIdentity,inventoryMatrix,Matrix.blockDiagonal'_apply,hij]
   · simp [Matrix.reindex_apply,speciesCoordinates,speciesInventory,speciesMatrix,
       inventoryWithIdentity,inventoryMatrix,Matrix.blockDiagonal'_apply,h]

end ExactFourier.Packing

end
end

section
noncomputable section
namespace ExactFourier.Packing
variable {τ : Type} [Fintype τ] [DecidableEq τ]
 {D : τ→Type} [∀ t,Fintype (D t)] [∀ t,DecidableEq (D t)]
 {A : ∀ t,Matrix (D t) (D t) ℂ}

theorem pair_baseline_price
    {τ : Type} [Fintype τ] [DecidableEq τ] {D : τ → Type} [(t : τ) → Fintype (D t)] [(t : τ) → DecidableEq (D t)] (p : τ→ℝ) (s : LivePair τ) :
 (∑ t,p t*(pairBaseline (D := D) s t : ℝ))=pairPrice (D := D) p s := by
 simp only [pairBaseline,Nat.cast_add,Nat.cast_mul,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_add,Finset.sum_add_distrib,pairPrice]
 have he : ∀ a : Option τ, ∀ n : ℕ,
   (∑ t,p t*((n : ℝ)*(if a=some t then 1 else 0)))=(n : ℝ)*speciesPrice p a := by
  intro a n
  cases a with
  | none => simp
  | some a =>
   simp only [Option.some.injEq,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
   ring
 rw [he,he]

theorem comparison_ineq (p : τ→ℝ) (c : PairComparison (A := A)) :
 (∑ t,p t*((c.delta t : ℤ) : ℝ))≤0 ↔ pairPrice (D := D) p c.pair≤c.word.weight p := by
 simp only [PairComparison.delta,Int.cast_sub,Int.cast_natCast,mul_sub,Finset.sum_sub_distrib]
 rw [pair_baseline_price,Word.weight_count]
 have he : (∑ t,p t*(c.word.count t : ℝ))=∑ t,(c.word.count t : ℝ)*p t := by
  apply Finset.sum_congr rfl
  intro t ht
  ring
 rw [he]
 exact sub_nonpos

end ExactFourier.Packing

end
end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.ComparisonRename
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
noncomputable section
open scoped Kronecker
namespace ExactFourier.Packing
variable {τ σ : Type}
 {D : τ→Type} [∀ t,Fintype (D t)] [∀ t,DecidableEq (D t)]
 {A : ∀ t,Matrix (D t) (D t) ℂ}
 {E : σ→Type} [∀ t,Fintype (E t)] [∀ t,DecidableEq (E t)]
 {B : ∀ t,Matrix (E t) (E t) ℂ}

theorem pairPrice_map
    {τ : Type} {σ : Type} {D : τ → Type} [(t : τ) → Fintype (D t)] [(t : τ) → DecidableEq (D t)] {E : σ → Type} [(t : σ) → Fintype (E t)] [(t : σ) → DecidableEq (E t)] (f : τ→σ) (e : ∀ t,D t≃E (f t)) (v : σ→ℝ) (p : LivePair τ) :
 pairPrice (D := E) v (mapPair f p)=pairPrice (D := D) (v∘f) p := by
 have hc : ∀ s : Option τ,Fintype.card (SpeciesDomain E (s.map f))=Fintype.card (SpeciesDomain D s) :=
  fun s=>(Fintype.card_congr (speciesEquiv f e s)).symm
 have hp : ∀ s : Option τ,speciesPrice v (s.map f)=speciesPrice (v∘f) s := by
  intro s; cases s <;> rfl
 dsimp [pairPrice,mapPair]
 rw [hc,hc,hp,hp]

@[simp] theorem PairComparison.rename_ineq (f : τ→σ) (e : ∀ t,D t≃E (f t))
 (he : ∀ t,Matrix.reindex (e t) (e t) (A t)=B (f t)) (c : PairComparison (A := A)) (v : σ→ℝ) :
 (pairPrice (D := E) v (c.rename f e he).pair≤(c.rename f e he).word.weight v) ↔
 pairPrice (D := D) (v∘f) c.pair≤c.word.weight (v∘f) := by
 dsimp only [PairComparison.rename]
 rw [pairPrice_map f e,Word.weight_reindex,Word.weight_rename]
end ExactFourier.Packing

end
end

section
noncomputable section
namespace ExactFourier.Packing

theorem Word.continuous_weight {τ : Type} {D : τ→Type}
 [∀ t,Fintype (D t)] [∀ t,DecidableEq (D t)]
 {A : ∀ t,Matrix (D t) (D t) ℂ} {α : Type} [Fintype α] [DecidableEq α]
 (f : τ→GMatrix) (W : Word D A α) : Continuous (fun p : GMatrix→ℝ=>W.weight (p∘f)) := by
 induction W with
 | nil => exact continuous_const
 | cons s W ih =>
  cases s with
  | mono M h => exact ih
  | call t e => exact (continuous_apply (f t)).add ih

theorem GlobalComparison.closed (c : GlobalComparison) : IsClosed {p : GMatrix→ℝ|c.holds p} := by
 apply isClosed_le _ (Word.continuous_weight c.family c.comparison.word)
 have hp : ∀ s : Option (Fin c.num),Continuous (fun p : GMatrix→ℝ=>speciesPrice (p∘c.family) s) := by
  intro s; cases s with
  | none => exact continuous_const
  | some t => exact continuous_apply (c.family t)
 exact (continuous_const.mul (hp _)).add (continuous_const.mul (hp _))

variable {τ : Type} [Fintype τ] [DecidableEq τ]
 (f : τ→GMatrix)

theorem GlobalConstraints.apply {p : GMatrix→ℝ} (hp : GlobalConstraints p)
 (c : PairComparison (D := fun t=>(f t).domain) (A := fun t=>(f t).mat)) :
 pairPrice (D := fun t=>(f t).domain) (p∘f) c.pair≤c.word.weight (p∘f) := by
 have hh := hp (toGlobalComparison f c)
 dsimp only [GlobalComparison.holds,toGlobalComparison] at hh
 have hh' := (PairComparison.rename_ineq (Fintype.equivFin τ)
  (fun t=>Equiv.cast (congrArg (fun t=>(f t).domain) ((Fintype.equivFin τ).symm_apply_apply t).symm))
  (fun t=>family_cast_matrix f ((Fintype.equivFin τ).symm_apply_apply t).symm)
  c (p∘f∘(Fintype.equivFin τ).symm)).mp hh
 simpa only [Function.comp_def,Equiv.symm_apply_apply] using hh'
end ExactFourier.Packing

end
end

section
noncomputable section
namespace ExactFourier.Packing
variable {τ : Type} [Fintype τ] [DecidableEq τ]
 {D : τ→Type} [∀ t,Fintype (D t)] [∀ t,DecidableEq (D t)]

theorem pair_baseline_sum
    {τ : Type} [Fintype τ] [DecidableEq τ] {D : τ → Type} [(t : τ) → Fintype (D t)] [(t : τ) → DecidableEq (D t)] (k : τ→ℕ) (I : ℕ) (t : τ) :
 (∑ p : LivePair τ,speciesCopies k I p.1.1*speciesCopies k I p.1.2*
    pairBaseline (D := D) p t)=2*k t*((∑ i,k i*Fintype.card (D i))+I) := by
 let f : (Option τ×Option τ)→ℕ := fun p=>
  speciesCopies k I p.1*speciesCopies k I p.2*
   (Fintype.card (SpeciesDomain D p.2)*(if p.1=some t then 1 else 0)+
    Fintype.card (SpeciesDomain D p.1)*(if p.2=some t then 1 else 0))
 have he : (∑ p : LivePair τ,f p.val)=∑ p,f p := by
  have h := Fintype.sum_subtype_add_sum_subtype (fun p : Option τ×Option τ=>p≠(none,none)) f
  have hz : (∑ p : {p : Option τ×Option τ // ¬p≠(none,none)},f p.val)=0 := by
   apply Finset.sum_eq_zero
   intro p hp
   have h : p.val=(none,none) := Classical.not_not.mp p.property
   simp [h,f,speciesCopies]
  rw [hz,add_zero] at h
  exact h
 change (∑ p : LivePair τ,f p.val)=_
 rw [he,Fintype.sum_prod_type]
 simp only [f,mul_add,Finset.sum_add_distrib]
 have hleft : (∑ s : Option τ,∑ r : Option τ,
    speciesCopies k I s*speciesCopies k I r*
     (Fintype.card (SpeciesDomain D r)*(if s=some t then 1 else 0)))=
    k t*((∑ i,k i*Fintype.card (D i))+I) := by
  have he : ∀ s r : Option τ,
      speciesCopies k I s*speciesCopies k I r*
       (Fintype.card (SpeciesDomain D r)*(if s=some t then 1 else 0))=
      if s=some t then k t*(speciesCopies k I r*Fintype.card (SpeciesDomain D r)) else 0 := by
   intro s r
   by_cases h : s=some t
   · subst s; simp only [ite_true,speciesCopies,mul_one]; ring
   · simp [h]
  simp_rw [he]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [← Finset.mul_sum,Fintype.sum_option]
  simp only [speciesCopies,SpeciesDomain,Fintype.card_unit,mul_one]
  congr 1
  omega
 rw [hleft]
 have hright : (∑ s : Option τ,∑ r : Option τ,
    speciesCopies k I s*speciesCopies k I r*
     (Fintype.card (SpeciesDomain D s)*(if r=some t then 1 else 0)))=
    k t*((∑ i,k i*Fintype.card (D i))+I) := by
  rw [Finset.sum_comm]
  convert hleft using 1
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro s hs
  ring
 rw [hright]
 ring

end ExactFourier.Packing

end
end

section
noncomputable section
namespace ExactFourier.Packing
variable {τ : Type} [Fintype τ] [DecidableEq τ]
 {D : τ→Type} [∀ t,Fintype (D t)] [∀ t,DecidableEq (D t)]
 {A : ∀ t,Matrix (D t) (D t) ℂ}
 {ρ : Type} [Fintype ρ] [DecidableEq ρ]

theorem familyProgram_matrix
    {τ : Type} [Fintype τ] [DecidableEq τ] {D : τ → Type} [(t : τ) → Fintype (D t)] [(t : τ) → DecidableEq (D t)] {A : (t : τ) → Matrix (D t) (D t) ℂ} {ρ : Type} [Fintype ρ] [DecidableEq ρ] (c : ρ→PairComparison (A := A)) (p : LivePair τ⊕ρ) :
 (familyProgram c p).matrix (A := A)=pairMatrix (A := A) (familyKey c p) := by
 cases p with
 | inl p => exact (Word.matrix_framed _).trans (standardPair_matrix p)
 | inr r => exact (Word.matrix_framed _).trans (c r).correct

theorem familyMultiplicity_key
    {τ : Type} [Fintype τ] [DecidableEq τ] {D : τ → Type} [(t : τ) → Fintype (D t)] [(t : τ) → DecidableEq (D t)] {A : (t : τ) → Matrix (D t) (D t) ℂ} {ρ : Type} [Fintype ρ] [DecidableEq ρ] (c : ρ→PairComparison (A := A)) (n : LivePair τ→ℕ) (a : ρ→ℕ)
 (h : ∀ p,(∑ r,if (c r).pair=p then a r else 0)≤n p) (s : LivePair τ) :
 (∑ p,if familyKey c p=s then familyMultiplicity c n a p else 0)=n s := by
 rw [Fintype.sum_sum_type]
 simp only [familyKey,familyMultiplicity]
 simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
 exact Nat.sub_add_cancel (h s)

theorem family_saving
    {τ : Type} [Fintype τ] [DecidableEq τ] {D : τ → Type} [(t : τ) → Fintype (D t)] [(t : τ) → DecidableEq (D t)] {A : (t : τ) → Matrix (D t) (D t) ℂ} {ρ : Type} [Fintype ρ] [DecidableEq ρ] (c : ρ→PairComparison (A := A)) (n : LivePair τ→ℕ) (a : ρ→ℕ)
 (h : ∀ p,(∑ r,if (c r).pair=p then a r else 0)≤n p) (t : τ) :
 (∑ p,(n p : ℤ)*pairBaseline (D := D) p t)-
 (∑ p,(familyMultiplicity c n a p : ℤ)*(familyProgram c p).types.count t)=
 ∑ r,(a r : ℤ)*(c r).delta t := by
 rw [Fintype.sum_sum_type]
 simp only [familyMultiplicity,familyProgram,Word.types_framed]
 simp only [show ∀ p : LivePair τ,((standardPair (A := A) p).calls).count t=pairBaseline (D := D) p t from fun p=>standardPair_count p t]
 simp only [Nat.cast_sub (h _),Finset.sum_sub_distrib,sub_mul]
 have hswap : (∑ p,(∑ r,if (c r).pair=p then (a r : ℤ) else 0)*pairBaseline (D := D) p t)=
      ∑ r,(a r : ℤ)*pairBaseline (D := D) (c r).pair t := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
 simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_zero] at *
 rw [hswap]
 simp only [PairComparison.delta,Word.count,mul_sub,Finset.sum_sub_distrib]
 ring

end ExactFourier.Packing

end
end

section
noncomputable section
namespace ExactFourier.Packing
variable {τ : Type} [Fintype τ] [DecidableEq τ]
 {D : τ→Type} [∀ t,Fintype (D t)] [∀ t,DecidableEq (D t)]
 {A : ∀ t,Matrix (D t) (D t) ℂ}
 {α : Type} [Fintype α] [DecidableEq α]

theorem slotMono_monomial
    {τ : Type} [Fintype τ] [DecidableEq τ] {D : τ → Type} [(t : τ) → Fintype (D t)] [(t : τ) → DecidableEq (D t)] {α : Type} [Fintype α] [DecidableEq α] (f : Option (Frame D α)) : MonomialMatrix (slotMono f) := by
 cases f with
 | none => exact MonomialMatrix.one
 | some f => exact f.monomial

theorem slotMatrix_extend
    {τ : Type} [Fintype τ] [DecidableEq τ] {D : τ → Type} [(t : τ) → Fintype (D t)] [(t : τ) → DecidableEq (D t)] {A : (t : τ) → Matrix (D t) (D t) ℂ} {α : Type} [Fintype α] [DecidableEq α] (W : FramedWord D α) {T : ℕ} (time : Fin W.frames.length→Fin T)
 (ht : Function.Injective time) (t : Fin T) :
 slotMatrix (A := A) (framedSlot W time t)=
   Function.extend time (fun i=>(W.frames.get i).matrix (A := A)) (fun _=>1) t := by
 classical
 by_cases h : ∃ i,time i=t
 · obtain ⟨i,rfl⟩ := h
   simp [framedSlot,ht.extend_apply,slotMatrix,slotMono,slotCall,Step.matrix,Frame.matrix]
 · simp [framedSlot,Function.extend_apply' _ _ _ h,slotMatrix,slotMono,slotCall,Step.matrix]

theorem slotMatrix_product (W : FramedWord D α) {T : ℕ} (time : Fin W.frames.length→Fin T)
 (ht : StrictMono time) :
 (List.ofFn (fun t=>slotMatrix (A := A) (framedSlot W time t))).prod * W.tail=W.matrix (A := A) := by
 simp_rw [slotMatrix_extend W time ht.injective]
 rw [ordered_padding time ht]
 change (List.ofFn (Frame.matrix∘W.frames.get)).prod*W.tail=(W.frames.map Frame.matrix).prod*W.tail
 rw [← List.map_ofFn]
 simp

variable {π : Type} [Fintype π] [DecidableEq π]
 {β : π→Type} [∀ p,Fintype (β p)] [∀ p,DecidableEq (β p)]

theorem framedLayer_product (W : ∀ p,FramedWord D (β p)) {T : ℕ}
 (time : ∀ p,Fin (W p).frames.length→Fin T) (ht : ∀ p,StrictMono (time p)) :
 (List.ofFn (framedLayer (A := A) W time)).prod * Matrix.blockDiagonal' (fun p=>(W p).tail)=
   Matrix.blockDiagonal' (fun p=>(W p).matrix (A := A)) := by
 let φ := Matrix.blockDiagonal'RingHom (m' := β) (α := ℂ)
 let f := fun t p=>slotMatrix (A := A) (framedSlot (W p) (time p) t)
 change (List.ofFn (φ∘f)).prod*φ (fun p=>(W p).tail)=φ (fun p=>(W p).matrix)
 rw [← List.map_ofFn,← map_list_prod,← map_mul]
 apply congrArg φ
 funext p
 change (List.ofFn f).prod p*(W p).tail=_
 have he := map_list_prod (Pi.evalMonoidHom (fun p=>Matrix (β p) (β p) ℂ) p) (List.ofFn f)
 rw [List.map_ofFn] at he
 change (List.ofFn f).prod p=(List.ofFn (fun t=>f t p)).prod at he
 rw [he]
 exact slotMatrix_product (W p) (time p) (ht p)

variable {ν : Type} [Fintype ν] [DecidableEq ν]

theorem gather_framed_slot (k : τ→ℕ) (S : ∀ p,Option (Frame D (β p)))
 (hc : ∀ t,Fintype.card {p // (slotCall (A := A) (S p)).kind=some t}=k t)
 (hw : Fintype.card (ActiveSpace D k ⊕ ν)≤Fintype.card (Σ p,β p)) :
 ∃ (M : Matrix (Σ p,β p) (Σ p,β p) ℂ) (e : ActiveSpace D k ⊕ ν ↪ (Σ p,β p)),
 MonomialMatrix M ∧ Matrix.blockDiagonal' (fun p=>slotMatrix (A := A) (S p))=
   M*Embedded.matrix e (inventoryWithIdentity (A := A) (ν := ν) k) := by
 obtain ⟨M,e,hM,he⟩ := assemble_slot (ν := ν) k (fun p=>slotCall (S p)) hc hw
 refine ⟨Matrix.blockDiagonal' (fun p=>slotMono (S p))*M,e,
   (MonomialMatrix.blockDiagonal' _ (fun p=>slotMono_monomial (S p))).mul hM,?_⟩
 change Matrix.blockDiagonal' (fun p=>slotMono (S p)*(slotCall (A := A) (S p)).matrix)=_
 rw [Matrix.blockDiagonal'_mul,he,mul_assoc]

end ExactFourier.Packing

end
end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.PackedSchedule
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
noncomputable section
namespace ExactFourier.Packing
variable {α γ : Type} [Fintype α] [Fintype γ] [DecidableEq α] [DecidableEq γ]

/-- Convert exact slot factorizations to a literal word, retaining the precise call count. -/
theorem pack_list (J : Matrix γ γ ℂ) (L : List (Matrix α α ℂ))
 (hL : ∀ B∈L,∃ (M : Matrix α α ℂ) (e : γ↪α),MonomialMatrix M ∧ B=M*Embedded.matrix e J) :
 ∃ W : Word (fun _ : Unit=>γ) (fun _=>J) α,W.matrix=L.prod ∧ W.calls.length=L.length := by
 induction L with
 | nil => exact ⟨[],rfl,rfl⟩
 | cons B L ih =>
   obtain ⟨M,e,hM,hB⟩ := hL B (List.mem_cons_self ..)
   obtain ⟨W,hW,hcount⟩ := ih (fun X hX=>hL X (List.mem_cons_of_mem _ hX))
   refine ⟨monoWord M hM++callWord () e++W,?_,?_⟩
   · simp only [Word.matrix_append,matrix_monoWord,matrix_callWord,hW,List.prod_cons,hB]
   · simp [hcount]

variable {τ : Type} [Fintype τ] [DecidableEq τ]
 {D : τ→Type} [∀ t,Fintype (D t)] [∀ t,DecidableEq (D t)]
 {A : ∀ t,Matrix (D t) (D t) ℂ}
 {π : Type} [Fintype π] [DecidableEq π]
 {β : π→Type} [∀ p,Fintype (β p)] [∀ p,DecidableEq (β p)]
 {ν : Type} [Fintype ν] [DecidableEq ν]

theorem packed_schedule (k : τ→ℕ) (W : ∀ p,FramedWord D (β p)) {T : ℕ}
 (time : ∀ p,Fin (W p).frames.length→Fin T) (ht : ∀ p,StrictMono (time p))
 (hc : ∀ s t,Fintype.card {p // (slotCall (A := A) (framedSlot (W p) (time p) s)).kind=some t}=k t)
 (hw : Fintype.card (ActiveSpace D k ⊕ ν)≤Fintype.card (Σ p,β p)) :
 ∃ V : Word (fun _ : Unit=>ActiveSpace D k ⊕ ν)
   (fun _=>inventoryWithIdentity (A := A) (ν := ν) k) (Σ p,β p),
 V.matrix=Matrix.blockDiagonal' (fun p=>(W p).matrix (A := A)) ∧ V.calls.length=T := by
 let J := inventoryWithIdentity (A := A) (ν := ν) k
 obtain ⟨V,hV,hcount⟩ := pack_list J (List.ofFn (framedLayer (A := A) W time)) (by
   intro B hB
   obtain ⟨s,rfl⟩ := List.mem_ofFn.mp hB
   exact gather_framed_slot k (fun p=>framedSlot (W p) (time p) s) (hc s) hw)
 let M := Matrix.blockDiagonal' (fun p=>(W p).tail)
 have hM : MonomialMatrix M := MonomialMatrix.blockDiagonal' _ (fun p=>(W p).tail_monomial)
 refine ⟨V++monoWord M hM,?_,?_⟩
 · rw [Word.matrix_append,matrix_monoWord,hV]
   exact framedLayer_product W time ht
 · simpa using hcount

end ExactFourier.Packing

end
end

section
namespace ExactFourier.Packing

private theorem quotient_lt {m F : ℕ} (j : Fin m) : j.val / F < m / F + 1 := by
  have h : j.val / F ≤ m / F := Nat.div_le_div_right (Nat.le_of_lt j.isLt)
  omega

/-- Within any one residue class, division by F is an injective label. -/
theorem same_remainder_card {m F : ℕ} (S : Finset (Fin m))
    (hS : ∀ i ∈ S, ∀ j ∈ S, i.val % F = j.val % F) : S.card ≤ m / F + 1 := by
  let q : Fin m → Fin (m / F + 1) := fun j => ⟨j.val / F, quotient_lt j⟩
  have hq : Set.InjOn q (↑S : Set (Fin m)) := by
    intro i hi j hj hij
    have hdiv : i.val / F = j.val / F := congrArg Fin.val hij
    have hmod := hS i hi j hj
    apply Fin.ext
    calc
      i.val = i.val % F + F * (i.val / F) := (Nat.mod_add_div i.val F).symm
      _ = j.val % F + F * (j.val / F) := by rw [hdiv, hmod]
      _ = j.val := Nat.mod_add_div j.val F
  rw [← Finset.card_image_of_injOn hq]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

/-- Every occurrence of a fixed program has at most floor(m/F)+1 copies in a slot. -/
theorem occurrence_card {m F o t : ℕ} :
    (Finset.univ.filter (fun j : Fin m => cyclicStart F j + o = t)).card ≤ m / F + 1 := by
  apply same_remainder_card (F := F)
  intro i hi j hj
  have hi' : cyclicStart F i + o = t := (Finset.mem_filter.mp hi).2
  have hj' : cyclicStart F j + o = t := (Finset.mem_filter.mp hj).2
  change i.val % F + o = t at hi'
  change j.val % F + o = t at hj'
  omega

theorem occurrence_card_real {m F o t : ℕ} (hF : 0 < F) :
    ((Finset.univ.filter (fun j : Fin m => cyclicStart F j + o = t)).card : ℝ) ≤
      (m : ℝ) / F + 1 := by
  have h := occurrence_card (m := m) (F := F) (o := o) (t := t)
  have hcast : ((Finset.univ.filter (fun j : Fin m => cyclicStart F j + o = t)).card : ℝ) ≤
      (m / F : ℕ) + 1 := by exact_mod_cast h
  have hf : (0 : ℝ) < F := by exact_mod_cast hF
  have hdiv : ((m / F : ℕ) : ℝ) ≤ (m : ℝ) / F := by
    apply (le_div_iff₀ hf).mpr
    exact_mod_cast Nat.div_mul_le_self m F
  linarith

variable {π τ : Type*} [Fintype π] [DecidableEq τ]

/-- The additive discrepancy is a constant depending only on the fixed program family,
not on sector multiplicities or on the number of slots. -/
theorem scheduledLoad_bound (P : π → List τ) (m : π → ℕ) (F : ℕ) (hF : 0 < F)
    (i : τ) (t : ℕ) :
    (scheduledLoad P m F i t : ℝ) ≤ (totalCalls P m i : ℝ) / F + ∑ p, ((P p).length : ℝ) := by
  classical
  have h : (scheduledLoad P m F i t : ℝ) ≤
      ∑ p, ((m p : ℝ) / F + 1) * (occurrences (P p) i).card := by
    simp only [scheduledLoad, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro p hp
    calc
      _ ≤ ∑ _o ∈ occurrences (P p) i, ((m p : ℝ) / F + 1) := by
        apply Finset.sum_le_sum
        intro o ho
        exact occurrence_card_real hF
      _ = _ := by simp [mul_comm]; ring
  have hlen : (∑ p, ((occurrences (P p) i).card : ℝ)) ≤ ∑ p, ((P p).length : ℝ) := by
    apply Finset.sum_le_sum
    intro p hp
    exact_mod_cast (Finset.card_le_univ (occurrences (P p) i)).trans_eq (Fintype.card_fin _)
  calc
    _ ≤ ∑ p, ((m p : ℝ) / F + 1) * (occurrences (P p) i).card := h
    _ = (totalCalls P m i : ℝ) / F + ∑ p, ((occurrences (P p) i).card : ℝ) := by
      simp [totalCalls, add_mul, Finset.sum_add_distrib, Finset.sum_div,
        div_mul_eq_mul_div]
    _ ≤ _ := by linarith

end ExactFourier.Packing

end

section
noncomputable section
namespace ExactFourier.Packing
variable {τ : Type} [Fintype τ] [DecidableEq τ]
 {D : τ→Type} [∀ t,Fintype (D t)] [∀ t,DecidableEq (D t)]
 {A : ∀ t,Matrix (D t) (D t) ℂ}
 {α : Type} [Fintype α] [DecidableEq α]

theorem framedSlot_type
    {τ : Type} [Fintype τ] [DecidableEq τ] {D : τ → Type} [(t : τ) → Fintype (D t)] [(t : τ) → DecidableEq (D t)] {A : (t : τ) → Matrix (D t) (D t) ℂ} {α : Type} [Fintype α] [DecidableEq α] (W : FramedWord D α) {T : ℕ}
 (time : Fin W.frames.length→Fin T) (ht : Function.Injective time) (s : Fin T) (t : τ) :
 (slotCall (A := A) (framedSlot W time s)).kind=some t ↔
   ∃ i,time i=s ∧ (W.frames.get i).type=t := by
 classical
 by_cases h : ∃ i,time i=s
 · obtain ⟨i,rfl⟩ := h
   simp only [framedSlot,ht.extend_apply,slotCall,Step.kind,Option.some.injEq]
   constructor
   · intro h; exact ⟨i,rfl,h⟩
   · rintro ⟨j,hj,hj'⟩; exact ht hj ▸ hj'
 · simp only [framedSlot,Function.extend_apply' _ _ _ h,slotCall,Step.kind]
   constructor
   · intro hh; cases hh
   · rintro ⟨i,hi,_⟩; exact h ⟨i,hi⟩ |>.elim

theorem card_subtype_sigma {π : Type} [Fintype π] {β : π→Type} [∀ p,Fintype (β p)]
 (P : ∀ p,β p→Prop) [∀ p,DecidablePred (P p)] :
 Fintype.card {x : Σ p,β p // P x.1 x.2}=∑ p,Fintype.card {x : β p // P p x} := by
 rw [Fintype.card_congr (subtypeSigmaAll P),Fintype.card_sigma]

variable {π : Type} [Fintype π] [DecidableEq π]
 {β : π→Type} [∀ p,Fintype (β p)] [∀ p,DecidableEq (β p)]

theorem slot_card
    {τ : Type} [Fintype τ] [DecidableEq τ] {D : τ → Type} [(t : τ) → Fintype (D t)] [(t : τ) → DecidableEq (D t)] {A : (t : τ) → Matrix (D t) (D t) ℂ} {π : Type} [Fintype π] [DecidableEq π] {β : π → Type} [(p : π) → Fintype (β p)] [(p : π) → DecidableEq (β p)] (W : ∀ p,FramedWord D (β p)) {T : ℕ}
 (time : ∀ p,Fin (W p).frames.length→Fin T) (ht : ∀ p,Function.Injective (time p))
 (s : Fin T) (t : τ) :
 Fintype.card {p // (slotCall (A := A) (framedSlot (W p) (time p) s)).kind=some t}=
 Fintype.card {v : Σ p,Fin (W p).frames.length //
   time v.1 v.2=s ∧ ((W v.1).frames.get v.2).type=t} := by
 classical
 let f : {v : Σ p,Fin (W p).frames.length //
   time v.1 v.2=s ∧ ((W v.1).frames.get v.2).type=t} →
   {p // (slotCall (A := A) (framedSlot (W p) (time p) s)).kind=some t} :=
   fun v=>⟨v.val.1,(framedSlot_type _ _ (ht _) _ _).mpr ⟨v.val.2,v.property⟩⟩
 apply (Fintype.card_congr (Equiv.ofBijective f ?_)).symm
 constructor
 · rintro ⟨⟨p,i⟩,hi⟩ ⟨⟨q,j⟩,hj⟩ h
   have hpq := congrArg Subtype.val h
   change p=q at hpq; subst q
   have hij := ht p (hi.1.trans hj.1.symm)
   change i=j at hij
   subst j; rfl
 · rintro ⟨p,hp⟩
   obtain ⟨i,hi⟩ := (framedSlot_type _ _ (ht _) _ _).mp hp
   exact ⟨⟨⟨p,i⟩,hi⟩,rfl⟩

end ExactFourier.Packing

end
end

section
noncomputable section
namespace ExactFourier.Packing
open Finset

/-- A monotone chronological listing cannot repeat a time after more than its capacity. -/
theorem monotone_fiber_gap {n T d : ℕ} (f : Fin n→Fin T) (hm : Monotone f)
 (hc : ∀ t,Fintype.card {i // f i=t}<d) {a b : Fin n}
 (hab : a.val+d≤b.val) : f a<f b := by
 have hab' : a≤b := by exact Fin.le_iff_val_le_val.mpr (by omega)
 have hle := hm hab'
 apply lt_of_le_of_ne hle
 intro he
 have hi : Icc a b ⊆ (univ.filter fun i=>f i=f a) := by
  intro i hi
  obtain ⟨hai,hib⟩ := mem_Icc.mp hi
  simp only [mem_filter,mem_univ,true_and]
  exact (hm hib |>.trans_eq he.symm).antisymm (hm hai)
 have hcard := card_le_card hi
 have hc' := hc (f a)
 rw [Fintype.card_subtype] at hc'
 rw [Fin.card_Icc] at hcard
 omega

theorem vacancy_listing {T n : ℕ} (c : Fin T→ℕ) (hn : ∑ t,c t=n) :
 ∃ f : Fin n→Fin T,Monotone f ∧ (∀ t,Fintype.card {i // f i=t}=c t) := by
 let V := Lex (Σ t,Fin (c t))
 have hV : Fintype.card V=n := by simpa [V,Fintype.card_sigma] using hn
 let e := Fintype.orderIsoFinOfCardEq V hV
 refine ⟨fun i=>(e i).1,?_,?_⟩
 · intro i j hij
   have hh := e.monotone hij
   rcases Sigma.Lex.le_def.mp hh with h|⟨h,_⟩
   · exact h.le
   · exact le_of_eq h
 · intro t
   let ef : {i : Fin n // (e i).1=t}≃{v : V // v.1=t} :=
     e.toEquiv.subtypeEquiv (fun _=>Iff.rfl)
   calc
    _ = Fintype.card {v : V // v.1=t} := Fintype.card_congr ef
    _ = Fintype.card (Fin (c t)) := Fintype.card_congr (sigmaFiberEquiv t)
    _ = c t := Fintype.card_fin _

/-- Cyclic vacancy allocation; no distribution assumption on the clustering of vacancies. -/
theorem exists_dummy_schedule {T d h k : ℕ} (c : Fin T→ℕ)
 (hc : ∀ t,c t≤k) (hkd : k<d) (hsum : ∑ t,c t=d*h) :
 ∃ time : Fin d→Fin h→Fin T,(∀ j,StrictMono (time j)) ∧
   ∀ t,Fintype.card {v : Fin d×Fin h // time v.1 v.2=t}=c t := by
 obtain ⟨f,hf,hfc⟩ := vacancy_listing c (hsum.trans (Nat.mul_comm d h))
 let e : Fin d×Fin h≃Fin (h*d) := (Equiv.prodComm _ _).trans finProdFinEquiv
 let time := fun j o=>f (e (j,o))
 refine ⟨time,?_,?_⟩
 · intro j a b hab
   apply monotone_fiber_gap f hf (fun t=>(hfc t).trans_lt ((hc t).trans_lt hkd))
   change (finProdFinEquiv (a,j)).val+d≤(finProdFinEquiv (b,j)).val
   change j.val+d*a.val+d≤j.val+d*b.val
   have hh : a.val+1≤b.val := hab
   have hm := Nat.mul_le_mul_left d hh
   rw [Nat.mul_add,Nat.mul_one] at hm
   omega
 · intro t
   let ef : {v : Fin d×Fin h // time v.1 v.2=t}≃{i : Fin (h*d) // f i=t} :=
     e.subtypeEquiv (fun _=>Iff.rfl)
   exact (Fintype.card_congr ef).trans (hfc t)

end ExactFourier.Packing

end
end

section
noncomputable section
namespace ExactFourier.Packing
variable {τ : Type} [Fintype τ] [DecidableEq τ]
 {D : τ→Type} [∀ t,Fintype (D t)] [∀ t,DecidableEq (D t)]
 {A : ∀ t,Matrix (D t) (D t) ℂ}

theorem exists_dummy_framed (W : ∀ t,FramedWord D (D t))
 (hW : ∀ t (o : Fin (W t).frames.length),((W t).frames.get o).type=t)
 {T : ℕ} (c : τ→Fin T→ℕ) (k d : τ→ℕ)
 (hc : ∀ t s,c t s≤k t) (hkd : ∀ t,k t<d t)
 (hsum : ∀ t,∑ s,c t s=d t*(W t).frames.length) :
 ∃ time : ∀ v : Σ t,Fin (d t),Fin (W v.1).frames.length→Fin T,
 (∀ v,StrictMono (time v)) ∧ ∀ s t,
 Fintype.card {v : Σ t,Fin (d t) //
   (slotCall (A := A) (framedSlot (W v.1) (time v) s)).kind=some t}=c t s := by
 classical
 choose time ht hcount using fun t=>exists_dummy_schedule (c t) (hc t) (hkd t) (hsum t)
 refine ⟨fun v=>time v.1 v.2,fun v=>ht v.1 v.2,?_⟩
 intro s t
 rw [slot_card _ _ (fun v=>(ht v.1 v.2).injective)]
 rw [card_subtype_sigma (fun (v : Σ t,Fin (d t)) (o : Fin (W v.1).frames.length)=>
   time v.1 v.2 o=s ∧ ((W v.1).frames.get o).type=t)]
 simp only [Fintype.sum_sigma]
 have he : ∀ i,(∑ j : Fin (d i),Fintype.card {o : Fin (W i).frames.length //
     time i j o=s ∧ ((W i).frames.get o).type=t})=if i=t then c t s else 0 := by
  intro i
  simp only [hW]
  by_cases h : i=t
  · subst i
    simp only [and_true,ite_true]
    have hh := hcount t s
    simpa only [Fintype.card_subtype,Finset.card_filter,Fintype.sum_prod_type] using hh
  · simp [h]
 simp only [he]
 simp

end ExactFourier.Packing

end
end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.SumFramed
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
noncomputable section
namespace ExactFourier.Packing
variable {τ : Type} [Fintype τ] [DecidableEq τ]
 {D : τ→Type} [∀ t,Fintype (D t)] [∀ t,DecidableEq (D t)]
 {A : ∀ t,Matrix (D t) (D t) ℂ}
 {π ρ : Type} [Fintype π] [Fintype ρ] [DecidableEq π] [DecidableEq ρ]
 {β : π→Type} {γ : ρ→Type} [∀ p,Fintype (β p)] [∀ p,DecidableEq (β p)]
 [∀ r,Fintype (γ r)] [∀ r,DecidableEq (γ r)]

theorem sumTime_strict
    {τ : Type} [Fintype τ] [DecidableEq τ] {D : τ → Type} [(t : τ) → Fintype (D t)] [(t : τ) → DecidableEq (D t)] {π : Type} {ρ : Type} [Fintype π] [Fintype ρ] [DecidableEq π] [DecidableEq ρ] {β : π → Type} {γ : ρ → Type} [(p : π) → Fintype (β p)] [(p : π) → DecidableEq (β p)] [(r : ρ) → Fintype (γ r)] [(r : ρ) → DecidableEq (γ r)] (W : ∀ p,FramedWord D (β p)) (V : ∀ r,FramedWord D (γ r)) {T : ℕ}
 (timeW : ∀ p,Fin (W p).frames.length→Fin T)
 (timeV : ∀ r,Fin (V r).frames.length→Fin T)
 (hW : ∀ p,StrictMono (timeW p)) (hV : ∀ r,StrictMono (timeV r)) :
 ∀ v,StrictMono (sumTime W V timeW timeV v) := by
 intro v; cases v with
 | inl p => exact hW p
 | inr r => exact hV r

theorem sum_slot_card
    {τ : Type} [Fintype τ] [DecidableEq τ] {D : τ → Type} [(t : τ) → Fintype (D t)] [(t : τ) → DecidableEq (D t)] {A : (t : τ) → Matrix (D t) (D t) ℂ} {π : Type} {ρ : Type} [Fintype π] [Fintype ρ] [DecidableEq π] [DecidableEq ρ] {β : π → Type} {γ : ρ → Type} [(p : π) → Fintype (β p)] [(p : π) → DecidableEq (β p)] [(r : ρ) → Fintype (γ r)] [(r : ρ) → DecidableEq (γ r)] (W : ∀ p,FramedWord D (β p)) (V : ∀ r,FramedWord D (γ r)) {T : ℕ}
 (timeW : ∀ p,Fin (W p).frames.length→Fin T)
 (timeV : ∀ r,Fin (V r).frames.length→Fin T) (s : Fin T) (t : τ) :
 Fintype.card {v //
   (slotCall (A := A) (framedSlot (sumFramed W V v) (sumTime W V timeW timeV v) s)).kind=some t}=
 Fintype.card {p // (slotCall (A := A) (framedSlot (W p) (timeW p) s)).kind=some t}+
 Fintype.card {r // (slotCall (A := A) (framedSlot (V r) (timeV r) s)).kind=some t} := by
 rw [Fintype.card_congr Equiv.subtypeSum,Fintype.card_sum]
 rfl

end ExactFourier.Packing

end
end

section
noncomputable section
namespace ExactFourier.Packing
variable {τ : Type} [Fintype τ] [DecidableEq τ]
 {D : τ→Type} [∀ t,Fintype (D t)] [∀ t,DecidableEq (D t)]
 {A : ∀ t,Matrix (D t) (D t) ℂ}
 {π ρ : Type} [Fintype π] [Fintype ρ] [DecidableEq π] [DecidableEq ρ]
 {β : π→Type} {γ : ρ→Type} [∀ p,Fintype (β p)] [∀ p,DecidableEq (β p)]
 [∀ r,Fintype (γ r)] [∀ r,DecidableEq (γ r)]

theorem matrix_sumFramed
    {τ : Type} [Fintype τ] [DecidableEq τ] {D : τ → Type} [(t : τ) → Fintype (D t)] [(t : τ) → DecidableEq (D t)] {A : (t : τ) → Matrix (D t) (D t) ℂ} {π : Type} {ρ : Type} [Fintype π] [Fintype ρ] [DecidableEq π] [DecidableEq ρ] {β : π → Type} {γ : ρ → Type} [(p : π) → Fintype (β p)] [(p : π) → DecidableEq (β p)] [(r : ρ) → Fintype (γ r)] [(r : ρ) → DecidableEq (γ r)] (W : ∀ p,FramedWord D (β p)) (V : ∀ r,FramedWord D (γ r)) :
 Matrix.reindex (Equiv.sumSigmaDistrib (SumDomain β γ)) (Equiv.sumSigmaDistrib (SumDomain β γ))
   (Matrix.blockDiagonal' (fun v=>(sumFramed W V v).matrix (A := A)))=
 Matrix.fromBlocks (Matrix.blockDiagonal' (fun p=>(W p).matrix (A := A))) 0 0
   (Matrix.blockDiagonal' (fun r=>(V r).matrix (A := A))) := by
 ext x y
 rcases x with ⟨p,a⟩|⟨r,a⟩ <;> rcases y with ⟨q,b⟩|⟨s,b⟩ <;>
   dsimp only [SumDomain,Sum.elim] at a b
 · change Matrix.blockDiagonal' (fun v=>(sumFramed W V v).matrix (A := A))
     ⟨Sum.inl p,a⟩ ⟨Sum.inl q,b⟩=Matrix.blockDiagonal' (fun p=>(W p).matrix (A := A)) ⟨p,a⟩ ⟨q,b⟩
   by_cases h : p=q
   · subst q; rw [Matrix.blockDiagonal'_apply_eq,Matrix.blockDiagonal'_apply_eq]; rfl
   · rw [Matrix.blockDiagonal'_apply_ne _ _ _ (by simpa using h),Matrix.blockDiagonal'_apply_ne _ _ _ h]
 · change Matrix.blockDiagonal' (fun v=>(sumFramed W V v).matrix (A := A))
     ⟨Sum.inl p,a⟩ ⟨Sum.inr s,b⟩=0
   exact Matrix.blockDiagonal'_apply_ne _ _ _ (by simp)
 · change Matrix.blockDiagonal' (fun v=>(sumFramed W V v).matrix (A := A))
     ⟨Sum.inr r,a⟩ ⟨Sum.inl q,b⟩=0
   exact Matrix.blockDiagonal'_apply_ne _ _ _ (by simp)
 · change Matrix.blockDiagonal' (fun v=>(sumFramed W V v).matrix (A := A))
     ⟨Sum.inr r,a⟩ ⟨Sum.inr s,b⟩=Matrix.blockDiagonal' (fun r=>(V r).matrix (A := A)) ⟨r,a⟩ ⟨s,b⟩
   by_cases h : r=s
   · subst s; rw [Matrix.blockDiagonal'_apply_eq,Matrix.blockDiagonal'_apply_eq]; rfl
   · rw [Matrix.blockDiagonal'_apply_ne _ _ _ (by simpa using h),Matrix.blockDiagonal'_apply_ne _ _ _ h]

variable (D) (α : Type) [Fintype α] [DecidableEq α]

theorem emptyTime_strict
    {τ : Type} [Fintype τ] [DecidableEq τ] (D : τ → Type) [(t : τ) → Fintype (D t)] [(t : τ) → DecidableEq (D t)] (α : Type) [Fintype α] [DecidableEq α] (T : ℕ) : StrictMono (emptyTime D α T) := by
 intro i; exact Fin.elim0 i

end ExactFourier.Packing

end
end

section
namespace ExactFourier.Packing

theorem list_count_get {τ : Type} [DecidableEq τ] (L : List τ) (t : τ) :
 (∑ i : Fin L.length,if L.get i=t then 1 else 0)=L.count t := by
 induction L with
 | nil => simp
 | cons a L ih =>
   simp only [List.length_cons]
   rw [Fin.sum_univ_succ]
   change (if a=t then 1 else 0)+(∑ i : Fin L.length,if L.get i=t then 1 else 0)=_
   rw [ih]
   simp [List.count_cons,add_comm]

theorem list_card_get {τ : Type} [DecidableEq τ] (L : List τ) (t : τ) :
 Fintype.card {i : Fin L.length // L.get i=t}=L.count t := by
 rw [Fintype.card_subtype,Finset.card_filter]
 exact list_count_get L t

theorem list_count_map_get {α τ : Type} [DecidableEq τ] (L : List α) (f : α→τ) (t : τ) :
 (∑ i : Fin L.length,if f (L.get i)=t then 1 else 0)=(L.map f).count t := by
 induction L with
 | nil => simp
 | cons a L ih =>
   simp only [List.length_cons]
   rw [Fin.sum_univ_succ]
   change (if f a=t then 1 else 0)+(∑ i : Fin L.length,if f (L.get i)=t then 1 else 0)=_
   rw [ih]
   simp [List.count_cons,add_comm]

end ExactFourier.Packing

end

section
noncomputable section
namespace ExactFourier.Packing
variable {τ : Type} [Fintype τ] [DecidableEq τ]
 {D : τ→Type} [∀ t,Fintype (D t)] [∀ t,DecidableEq (D t)]
 {A : ∀ t,Matrix (D t) (D t) ℂ}
 {π : Type} [Fintype π] [DecidableEq π]
 {β : π→Type} [∀ p,Fintype (β p)] [∀ p,DecidableEq (β p)]

theorem slot_card_sum (W : ∀ p,FramedWord D (β p)) {T : ℕ}
 (time : ∀ p,Fin (W p).frames.length→Fin T) (ht : ∀ p,Function.Injective (time p))
 (s : Fin T) (t : τ) :
 Fintype.card {p // (slotCall (A := A) (framedSlot (W p) (time p) s)).kind=some t}=
 ∑ p,∑ o : Fin (W p).frames.length,
   if time p o=s ∧ ((W p).frames.get o).type=t then 1 else 0 := by
 rw [slot_card W time ht]
 simp only [Fintype.card_subtype,Finset.card_filter,Fintype.sum_sigma]

theorem slot_card_total (W : ∀ p,FramedWord D (β p)) {T : ℕ}
 (time : ∀ p,Fin (W p).frames.length→Fin T) (ht : ∀ p,Function.Injective (time p)) (t : τ) :
 (∑ s : Fin T,Fintype.card {p // (slotCall (A := A) (framedSlot (W p) (time p) s)).kind=some t})=
 ∑ p,(W p).types.count t := by
 simp_rw [slot_card_sum W time ht]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro p hp
 rw [Finset.sum_comm]
 have he : (∑ o : Fin (W p).frames.length,∑ s : Fin T,
     if time p o=s ∧ ((W p).frames.get o).type=t then 1 else 0)=
     ∑ o : Fin (W p).frames.length,if ((W p).frames.get o).type=t then 1 else 0 := by
  apply Finset.sum_congr rfl
  intro o ho
  simp only [List.get_eq_getElem]
  by_cases h : (W p).frames[o.val].type=t <;> simp [h]
 rw [he]
 exact list_count_map_get (W p).frames Frame.type t

end ExactFourier.Packing

end
end

section
noncomputable section
namespace ExactFourier.Packing
variable {τ : Type} [Fintype τ] [DecidableEq τ]
 {D : τ→Type} [∀ t,Fintype (D t)] [∀ t,DecidableEq (D t)]
 {A : ∀ t,Matrix (D t) (D t) ℂ}
 {π : Type} [Fintype π] [DecidableEq π]
 {β : π→Type} [∀ p,Fintype (β p)] [∀ p,DecidableEq (β p)]
 {ν : Type} [Fintype ν] [DecidableEq ν]

theorem complete_and_pack (k : τ→ℕ) (W : ∀ p,FramedWord D (β p))
 (dummy : ∀ t,FramedWord D (D t))
 (hdummy : ∀ t,(dummy t).matrix (A := A)=1)
 (hdtype : ∀ t (o : Fin (dummy t).frames.length),((dummy t).frames.get o).type=t)
 {T : ℕ} (time : ∀ p,Fin (W p).frames.length→Fin T)
 (htime : ∀ p,StrictMono (time p))
 (hload : ∀ s t,Fintype.card {p //
   (slotCall (A := A) (framedSlot (W p) (time p) s)).kind=some t}≤k t)
 (d : τ→ℕ) (hkd : ∀ t,k t<d t)
 (hdef : ∀ t,k t*T-(∑ p,(W p).types.count t)=d t*(dummy t).frames.length)
 (R : ℕ) (hR : ∑ t,d t*Fintype.card (D t)≤R)
 (hw : Fintype.card (ActiveSpace D k ⊕ ν)≤Fintype.card (Σ p,β p)+R) :
 ∃ V : Word (fun _ : Unit=>ActiveSpace D k ⊕ ν)
   (fun _=>inventoryWithIdentity (A := A) (ν := ν) k) ((Σ p,β p)⊕Fin R),
 V.matrix=Matrix.fromBlocks (Matrix.blockDiagonal' (fun p=>(W p).matrix (A := A))) 0 0 1 ∧
 V.calls.length=T := by
 classical
 let load := fun s t=>Fintype.card {p //
   (slotCall (A := A) (framedSlot (W p) (time p) s)).kind=some t}
 let c := fun t s=>k t-load s t
 have hc : ∀ t s,c t s≤k t := fun _ _=>Nat.sub_le ..
 have hsum : ∀ t,∑ s,c t s=d t*(dummy t).frames.length := by
  intro t
  unfold c
  rw [Finset.sum_tsub_distrib _ (fun s _=>hload s t)]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  rw [Nat.mul_comm T (k t)]
  change k t*T-(∑ s,load s t)=_
  have he := slot_card_total (A := A) W time (fun p=>(htime p).injective) t
  rw [he,hdef t]
 obtain ⟨dt,hdt,hdc⟩ := exists_dummy_framed dummy hdtype c k d hc hkd hsum
 let r := R-∑ t,d t*Fintype.card (D t)
 let E := fun _ : Unit=>emptyFramed D (Fin r)
 let Vd := fun v : Inventory d=>dummy v.1
 let B := sumFramed Vd E
 let bt := sumTime Vd E dt (fun _=>emptyTime D (Fin r) T)
 have hbt : ∀ v,StrictMono (bt v) := sumTime_strict Vd E dt _ hdt (fun _=>emptyTime_strict D _ _)
 have hbc : ∀ s t,Fintype.card {v //
     (slotCall (A := A) (framedSlot (B v) (bt v) s)).kind=some t}=c t s := by
  intro s t
  rw [sum_slot_card]
  change Fintype.card {v : Inventory d //
   (slotCall (A := A) (framedSlot (dummy v.1) (dt v) s)).kind=some t}+
   Fintype.card {v : Unit //
   (slotCall (A := A) (framedSlot (emptyFramed D (Fin r)) (emptyTime D (Fin r) T) s)).kind=some t}=_
  rw [hdc,empty_slot_card,add_zero]
 let Γ := SumDomain (fun v : Inventory d=>D v.1) (fun _ : Unit=>Fin r)
 have hΓ : Fintype.card (Σ v,Γ v)=R := by
  simp only [Fintype.card_sigma,Fintype.sum_sum_type]
  simp only [Γ,SumDomain,Fintype.sum_sigma,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul]
  simp only [Fintype.card_unit,one_mul]
  change (∑ t,∑ _ : Fin (d t),Fintype.card (D t))+r=R
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  exact Nat.add_sub_of_le hR
 let eb : (Σ v,Γ v)≃Fin R := Fintype.equivOfCardEq (hΓ.trans (Fintype.card_fin R).symm)
 let all := sumFramed W B
 let atime := sumTime W B time bt
 have hat : ∀ v,StrictMono (atime v) := sumTime_strict W B time bt htime hbt
 have hac : ∀ s t,Fintype.card {v //
     (slotCall (A := A) (framedSlot (all v) (atime v) s)).kind=some t}=k t := by
  intro s t
  rw [sum_slot_card,hbc]
  exact Nat.add_sub_of_le (hload s t)
 let es := Equiv.sumSigmaDistrib (SumDomain β Γ)
 let e : (Σ v,SumDomain β Γ v)≃((Σ p,β p)⊕Fin R) :=
   es.trans ((Equiv.refl _).sumCongr eb)
 have hwidth : Fintype.card (ActiveSpace D k ⊕ ν)≤Fintype.card (Σ v,SumDomain β Γ v) := by
  rw [Fintype.card_congr e]
  simpa only [Fintype.card_sum,Fintype.card_fin] using hw

 obtain ⟨V,hV,hcount⟩ := packed_schedule k all atime hat hac hwidth
 refine ⟨V.reindex e,?_,by simpa using hcount⟩
 rw [Word.matrix_reindex,hV]
 have hB : Matrix.blockDiagonal' (fun v=>(B v).matrix (A := A))=1 := by
  have hh : (fun v=>(B v).matrix (A := A))=1 := by
   funext v
   cases v with
   | inl v => exact hdummy v.1
   | inr v => exact emptyFramed_matrix D _
  rw [hh]
  exact Matrix.blockDiagonal'_one
 have hydro := matrix_sumFramed (A := A) W B
 rw [hB] at hydro
 change Matrix.reindex ((Equiv.refl _).sumCongr eb) ((Equiv.refl _).sumCongr eb)
   (Matrix.reindex es es (Matrix.blockDiagonal' (fun v=>(all v).matrix (A := A))))=_
 rw [hydro]
 ext x y
 cases x <;> cases y <;> simp [Matrix.reindex_apply,Matrix.one_apply]

end ExactFourier.Packing

end
end

section
noncomputable section
namespace ExactFourier.Packing
variable {τ : Type} [Fintype τ] [DecidableEq τ]
 {D : τ→Type} [∀ t,Fintype (D t)] [∀ t,DecidableEq (D t)]
 {A : ∀ t,Matrix (D t) (D t) ℂ}
 {π : Type} [Fintype π] [DecidableEq π]
 {β : π→Type} [∀ p,Fintype (β p)] [∀ p,DecidableEq (β p)]

theorem cyclicTime_strict
    {τ : Type} [Fintype τ] [DecidableEq τ] {D : τ → Type} [(t : τ) → Fintype (D t)] [(t : τ) → DecidableEq (D t)] {π : Type} [Fintype π] [DecidableEq π] {β : π → Type} [(p : π) → Fintype (β p)] [(p : π) → DecidableEq (β p)] (W : ∀ p,FramedWord D (β p)) (m : π→ℕ) (F L : ℕ)
 (hF : 0<F) (hL : ∀ p,(W p).frames.length≤L) (v : Σ p,Fin (m p)) :
 StrictMono (cyclicTime W m F L hF hL v) := by
 intro a b hab
 exact Nat.add_lt_add_left hab _

theorem cyclic_slot_card (W : ∀ p,FramedWord D (β p)) (m : π→ℕ) (F L : ℕ)
 (hF : 0<F) (hL : ∀ p,(W p).frames.length≤L) (s : Fin (F+L-1)) (t : τ) :
 Fintype.card {v : Σ p,Fin (m p) //
   (slotCall (A := A) (framedSlot (W v.1) (cyclicTime W m F L hF hL v) s)).kind=some t}=
 scheduledLoad (fun p=>(W p).types) m F t s.val := by
 rw [slot_card_sum _ _ (fun v=>(cyclicTime_strict W m F L hF hL v).injective)]
 simp only [Fintype.sum_sigma,scheduledLoad]
 apply Finset.sum_congr rfl
 intro p hp
 change (∑ j : Fin (m p),∑ o : Fin (W p).frames.length,
   if cyclicTime W m F L hF hL ⟨p,j⟩ o=s ∧ ((W p).frames.get o).type=t then 1 else 0)=_
 rw [Finset.sum_comm]
 simp only [occurrences,FramedWord.types]
 simp only [Finset.sum_filter,List.get_eq_getElem,List.getElem_map,
   Finset.card_filter,cyclicTime,Fin.ext_iff]
 refine Finset.sum_equiv (finCongr (List.length_map (as := (W p).frames) (f := Frame.type)).symm) (fun _=>by constructor <;> intro _ <;> exact Finset.mem_univ _) ?_
 intro o ho
 by_cases h : ((W p).frames.get o).type=t
 · simp only [List.get_eq_getElem] at h
   simp only [finCongr,Equiv.coe_fn_mk,Fin.val_cast,h,and_true,ite_true]
   rfl
 · simp only [List.get_eq_getElem] at h
   simp only [finCongr,Equiv.coe_fn_mk,Fin.val_cast,h,and_false,ite_false,Finset.sum_const_zero]

theorem cyclic_slot_bound (W : ∀ p,FramedWord D (β p)) (m : π→ℕ) (F L : ℕ)
 (hF : 0<F) (hL : ∀ p,(W p).frames.length≤L) (s : Fin (F+L-1)) (t : τ) :
 (Fintype.card {v : Σ p,Fin (m p) //
   (slotCall (A := A) (framedSlot (W v.1) (cyclicTime W m F L hF hL v) s)).kind=some t} : ℝ)≤
 (∑ p,m p*(W p).types.count t : ℕ)/ (F : ℝ)+∑ p,((W p).frames.length : ℝ) := by
 rw [cyclic_slot_card W m F L hF hL]
 have he : totalCalls (fun p=>(W p).types) m t=∑ p,m p*(W p).types.count t := by
  unfold totalCalls
  apply Finset.sum_congr rfl
  intro p hp
  congr 1
  exact (Fintype.card_subtype _).symm.trans (list_card_get _ _)
 have h := scheduledLoad_bound (fun p=>(W p).types) m F hF t s.val
 rw [he] at h
 simpa only [FramedWord.types,List.length_map] using h

end ExactFourier.Packing

end
end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.LiveSectors
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
noncomputable section
namespace ExactFourier.Packing
variable {τ : Type} [Fintype τ] [DecidableEq τ]
 {D : τ→Type} [∀ t,Fintype (D t)] [∀ t,DecidableEq (D t)]
 {A : ∀ t,Matrix (D t) (D t) ℂ}

theorem live_matrix_on (k : τ→ℕ) (I : ℕ)
 (x y : LiveSpace D k I⊕(Fin I×Fin I)) :
 Matrix.kronecker (speciesInventory (speciesCopies k I) (speciesMatrix (A := A)))
   (speciesInventory (speciesCopies k I) (speciesMatrix (A := A)))
   (liveCoordinates k I x) (liveCoordinates k I y)=
 Matrix.fromBlocks (liveMatrix (A := A) k I) 0 0 1 x y := by
 rw [inventory_tensor_sectors]
 rcases x with ⟨p,ij,a⟩|ij <;> rcases y with ⟨q,kl,b⟩|kl
 · change Matrix.blockDiagonal' (fun p : Option τ×Option τ=>Matrix.kronecker
     (1 : Matrix (Fin (speciesCopies k I p.1)×Fin (speciesCopies k I p.2))
       (Fin (speciesCopies k I p.1)×Fin (speciesCopies k I p.2)) ℂ)
     (Matrix.kronecker (speciesMatrix (A := A) p.1) (speciesMatrix (A := A) p.2)))
     ⟨p.val,ij,a⟩ ⟨q.val,kl,b⟩=liveMatrix k I ⟨p,ij,a⟩ ⟨q,kl,b⟩
   by_cases h : p=q
   · subst q; rw [Matrix.blockDiagonal'_apply_eq]
     change _=Matrix.blockDiagonal' (fun p : LivePair τ=>Matrix.kronecker
       (1 : Matrix (Fin (speciesCopies k I p.1.1)×Fin (speciesCopies k I p.1.2))
         (Fin (speciesCopies k I p.1.1)×Fin (speciesCopies k I p.1.2)) ℂ)
       (pairMatrix (A := A) p)) ⟨p,ij,a⟩ ⟨p,kl,b⟩
     rw [Matrix.blockDiagonal'_apply_eq]
     rfl
   · rw [Matrix.blockDiagonal'_apply_ne _ _ _ (fun hh=>h (Subtype.ext hh))]
     exact (Matrix.blockDiagonal'_apply_ne (fun p : LivePair τ=>Matrix.kronecker
       (1 : Matrix (Fin (speciesCopies k I p.1.1)×Fin (speciesCopies k I p.1.2))
         (Fin (speciesCopies k I p.1.1)×Fin (speciesCopies k I p.1.2)) ℂ)
       (pairMatrix (A := A) p)) _ _ h).symm
 · change Matrix.blockDiagonal' (fun p : Option τ×Option τ=>Matrix.kronecker
     (1 : Matrix (Fin (speciesCopies k I p.1)×Fin (speciesCopies k I p.2))
       (Fin (speciesCopies k I p.1)×Fin (speciesCopies k I p.2)) ℂ)
     (Matrix.kronecker (speciesMatrix (A := A) p.1) (speciesMatrix (A := A) p.2)))
     ⟨p.val,ij,a⟩ ⟨(none,none),kl,(),()⟩=0
   exact Matrix.blockDiagonal'_apply_ne _ _ _ p.property
 · change Matrix.blockDiagonal' (fun p : Option τ×Option τ=>Matrix.kronecker
     (1 : Matrix (Fin (speciesCopies k I p.1)×Fin (speciesCopies k I p.2))
       (Fin (speciesCopies k I p.1)×Fin (speciesCopies k I p.2)) ℂ)
     (Matrix.kronecker (speciesMatrix (A := A) p.1) (speciesMatrix (A := A) p.2)))
     ⟨(none,none),ij,(),()⟩ ⟨q.val,kl,b⟩=0
   exact Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm q.property)
 · change Matrix.blockDiagonal' (fun p : Option τ×Option τ=>Matrix.kronecker
     (1 : Matrix (Fin (speciesCopies k I p.1)×Fin (speciesCopies k I p.2))
       (Fin (speciesCopies k I p.1)×Fin (speciesCopies k I p.2)) ℂ)
     (Matrix.kronecker (speciesMatrix (A := A) p.1) (speciesMatrix (A := A) p.2)))
     ⟨(none,none),ij,(),()⟩ ⟨(none,none),kl,(),()⟩=(1 : Matrix _ _ ℂ) ij kl
   simp [Matrix.blockDiagonal'_apply_eq,speciesMatrix]

theorem live_matrix_reindex (k : τ→ℕ) (I : ℕ) :
 Matrix.reindex (liveCoordinates k I) (liveCoordinates k I)
   (Matrix.fromBlocks (liveMatrix (A := A) k I) 0 0 (1 : Matrix (Fin I×Fin I) _ ℂ))=
 Matrix.kronecker (speciesInventory (speciesCopies k I) (speciesMatrix (A := A)))
   (speciesInventory (speciesCopies k I) (speciesMatrix (A := A))) := by
 ext x y
 obtain ⟨x,rfl⟩ := (liveCoordinates (D := D) k I).surjective x
 obtain ⟨y,rfl⟩ := (liveCoordinates (D := D) k I).surjective y
 simpa only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply] using
  (live_matrix_on (A := A) k I x y).symm

end ExactFourier.Packing

end
end

section
noncomputable section
namespace ExactFourier.Packing
variable {σ π : Type} [Fintype σ] [DecidableEq σ] [Fintype π] [DecidableEq π]
 {E : σ→Type} [∀ s,Fintype (E s)] [∀ s,DecidableEq (E s)]
 {B : ∀ s,Matrix (E s) (E s) ℂ}

theorem copy_fiber_card
    {σ : Type} {π : Type} [Fintype σ] [DecidableEq σ] [Fintype π] [DecidableEq π] (key : π→σ) (m : π→ℕ) (s : σ) :
 Fintype.card {v : Σ p,Fin (m p) // key v.1=s}=∑ p,if key p=s then m p else 0 := by
 rw [Fintype.card_congr (subtypeSigmaAll (fun p (_ : Fin (m p))=>key p=s))]
 simp only [Fintype.card_sigma]
 apply Finset.sum_congr rfl
 intro p hp
 by_cases h : key p=s
 · simp [h]
 · simp [h]

theorem copies_equiv {κ : σ→Type} [∀ s,Fintype (κ s)] [∀ s,DecidableEq (κ s)]
 (key : π→σ) (m : π→ℕ)
 (h : ∀ s,(∑ p,if key p=s then m p else 0)=Fintype.card (κ s)) :
 ∃ e : (Σ v : Σ p,Fin (m p),E (key v.1))≃(Σ v : Σ s,κ s,E v.1),
 Matrix.reindex e e (Matrix.blockDiagonal' (fun v : Σ p,Fin (m p)=>B (key v.1)))=
   Matrix.blockDiagonal' (fun v : Σ s,κ s=>B v.1) := by
 obtain ⟨f,hf⟩ := exists_colorEquiv (fun v : Σ p,Fin (m p)=>key v.1) (fun v : Σ s,κ s=>v.1) (by
  intro s
  rw [copy_fiber_card]
  rw [Fintype.card_congr (sigmaFstFiber κ s)]
  exact h s)
 exact ⟨colorEquiv _ _ f hf,coloredBlock_reindex _ _ f hf⟩

theorem copyCoordinates_matrix
    {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → Type} [(s : σ) → Fintype (E s)] [(s : σ) → DecidableEq (E s)] {B : (s : σ) → Matrix (E s) (E s) ℂ} (κ : σ→Type) [∀ s,Fintype (κ s)] [∀ s,DecidableEq (κ s)] :
 Matrix.reindex (copyCoordinates (E := E) κ) (copyCoordinates κ)
   (Matrix.blockDiagonal' (fun v : Σ s,κ s=>B v.1))=
 Matrix.blockDiagonal' (fun s=>Matrix.kronecker (1 : Matrix (κ s) _ ℂ) (B s)) := by
 ext ⟨s,i,a⟩ ⟨t,j,b⟩
 change Matrix.blockDiagonal' (fun v : Σ s,κ s=>B v.1) ⟨⟨s,i⟩,a⟩ ⟨⟨t,j⟩,b⟩=_
 by_cases h : s=t
 · subst t
   rw [Matrix.blockDiagonal'_apply_eq]
   by_cases hij : i=j
   · subst j; rw [Matrix.blockDiagonal'_apply_eq]; simp
   · rw [Matrix.blockDiagonal'_apply_ne _ _ _ (fun hh=>hij (eq_of_heq (Sigma.mk.inj_iff.mp hh).2))]
     simp [hij]
 · rw [Matrix.blockDiagonal'_apply_ne _ _ _ (fun hh=>h (congrArg Sigma.fst hh)),
     Matrix.blockDiagonal'_apply_ne _ _ _ h]

end ExactFourier.Packing

end
end

section
noncomputable section
namespace ExactFourier.Packing
variable {α : Type} [Fintype α] [DecidableEq α]



theorem singleStepFin_matrix (e : α≃Fin (Fintype.card α))
 (f : (α×α)≃Fin (Fintype.card α^2)) (A : Matrix α α ℂ)
 (s : Step (fun _ : Unit=>α) (fun _=>A) (α×α)) :
 (singleStepFin e f A s).matrix=Matrix.reindex f f s.matrix := by
 cases s with
 | mono M hM => rfl
 | call t g =>
  simp only [singleStepFin,WordStep.matrix,embeddedCall_eq,Step.matrix]
  rw [← Embedded.matrix_comp,← Embedded.matrix_comp,Embedded.matrix_equiv]
  have he : Matrix.reindex e.symm e.symm (Matrix.reindex e e A)=A := by
   ext i j; simp [Matrix.reindex_apply]
  rw [Embedded.matrix_equiv,he]

theorem squareFinEquiv_tensor
    {α : Type} [Fintype α] [DecidableEq α] (e : α≃Fin (Fintype.card α)) (A : Matrix α α ℂ) :
 Matrix.reindex (squareFinEquiv e) (squareFinEquiv e) (Matrix.kronecker A A)=
 tensorPower (Matrix.reindex e e A) 2 := by
 ext i j
 simp [squareFinEquiv,Matrix.reindex_apply,tensorPower,Fin.prod_univ_two]

theorem square_win_implies_finite_win (A : Matrix α α ℂ) (hA : IsUnit A)
 (hna : ¬MonomialMatrix A)
 (W : Word (fun _ : Unit=>α) (fun _=>A) (α×α))
 (hW : W.matrix=Matrix.kronecker A A) (hc : W.calls.length<2*Fintype.card α) :
 FiniteWinStatement := by
 let q := Fintype.card α
 let e := Fintype.equivFin α
 let f := squareFinEquiv e
 let V := (W.map (singleStepFin e f A)).reverse
 refine ⟨q,Matrix.reindex e e A,?_,?_,2,by omega,V,?_,?_⟩
 · exact hA.map (Matrix.reindexAlgEquiv ℂ ℂ e).toMonoidHom
 · intro hm
   have h := (show MonomialMatrix (Matrix.reindex e e A) from hm).reindex e.symm
   apply hna
   have he : Matrix.reindex e.symm e.symm (Matrix.reindex e e A)=A := by
    ext i j; simp [Matrix.reindex_apply]
   rw [he] at h
   exact h
 · simp only [wordMatrix,V,List.map_reverse,List.reverse_reverse,List.map_map]
   simp only [Function.comp_def,singleStepFin_matrix]
   rw [show W.map (fun x=>Matrix.reindex f f x.matrix)=
     (W.map Step.matrix).map (Matrix.reindexAlgEquiv ℂ ℂ f).toMonoidHom from (List.map_map ..).symm]
   rw [← map_list_prod]
   change Matrix.reindex f f W.matrix=_
   rw [hW]
   exact squareFinEquiv_tensor e A
 · have he : (W.map (fun s=>(singleStepFin e f A s).calls)).sum=W.calls.length := by
    clear hW hc V
    induction W with
    | nil => rfl
    | cons s W ih =>
      cases s with
      | mono M hm => simpa only [List.map_cons,List.sum_cons,singleStepFin,WordStep.calls,
          Word.calls,List.filterMap_cons,Step.kind,zero_add] using ih
      | call t g =>
        change 1+(W.map (fun s=>(singleStepFin e f A s).calls)).sum=(Word.calls W).length+1
        omega
   simpa only [wordCalls,V,List.map_reverse,List.sum_reverse,List.map_map,Function.comp_def,he,
     Nat.reduceSub,pow_one] using hc

end ExactFourier.Packing

end
end

section
noncomputable section
namespace ExactFourier.Packing
variable {τ : Type} [Fintype τ] [DecidableEq τ]
 {D : τ→Type} [∀ t,Fintype (D t)] [∀ t,DecidableEq (D t)]
 {A : ∀ t,Matrix (D t) (D t) ℂ}
 {π : Type} [Fintype π] [DecidableEq π]

theorem family_square_win (k : τ→ℕ) (I : ℕ)
 (key : π→LivePair τ) (W : ∀ p,FramedWord D (PairDomain D (key p))) (m : π→ℕ)
 (hW : ∀ p,(W p).matrix (A := A)=pairMatrix (A := A) (key p))
 (hnum : ∀ s,(∑ p,if key p=s then m p else 0)=
   speciesCopies k I s.1.1*speciesCopies k I s.1.2)
 (dummy : ∀ t,FramedWord D (D t))
 (hdummy : ∀ t,(dummy t).matrix (A := A)=1)
 (hdtype : ∀ t (o : Fin (dummy t).frames.length),((dummy t).frames.get o).type=t)
 {T : ℕ} (time : ∀ v : Σ p,Fin (m p),Fin (W v.1).frames.length→Fin T)
 (htime : ∀ v,StrictMono (time v))
 (hload : ∀ s t,Fintype.card {v : Σ p,Fin (m p) //
   (slotCall (A := A) (framedSlot (W v.1) (time v) s)).kind=some t}≤k t)
 (d : τ→ℕ) (hkd : ∀ t,k t<d t)
 (hdef : ∀ t,k t*T-(∑ p,m p*(W p).types.count t)=d t*(dummy t).frames.length)
 (hR : ∑ t,d t*Fintype.card (D t)≤I^2)
 (hJ : IsUnit (inventoryWithIdentity (A := A) (ν := Fin I) k))
 (hnJ : ¬MonomialMatrix (inventoryWithIdentity (A := A) (ν := Fin I) k))
 (hT : T<2*Fintype.card (ActiveSpace D k⊕Fin I)) : FiniteWinStatement := by
 classical
 let κ := fun s : LivePair τ=>Fin (speciesCopies k I s.1.1)×Fin (speciesCopies k I s.1.2)
 obtain ⟨ec,hec⟩ := copies_equiv (B := pairMatrix (A := A)) (κ := κ) key m
   (by intro s; simpa [κ] using hnum s)
 let ep := ec.trans (copyCoordinates κ)
 have hep : Matrix.reindex ep ep (Matrix.blockDiagonal' (fun v : Σ p,Fin (m p)=>(W v.1).matrix (A := A)))=
   liveMatrix (A := A) k I := by
  simp only [hW]
  rw [← reindex_comp,hec,copyCoordinates_matrix]
  rfl
 let er : Fin (I^2)≃(Fin I×Fin I) := (finCongr (pow_two I)).trans finProdFinEquiv.symm
 let ej := speciesCoordinates (D := D) k I
 let e := ((ep.sumCongr er).trans (liveCoordinates k I)).trans (ej.symm.prodCongr ej.symm)
 have he : Matrix.reindex e e
   (Matrix.fromBlocks (Matrix.blockDiagonal' (fun v : Σ p,Fin (m p)=>(W v.1).matrix (A := A))) 0 0
     (1 : Matrix (Fin (I^2)) _ ℂ))=
   Matrix.kronecker (inventoryWithIdentity (A := A) (ν := Fin I) k)
     (inventoryWithIdentity (A := A) (ν := Fin I) k) := by
  rw [show e=((ep.sumCongr er).trans (liveCoordinates k I)).trans (ej.symm.prodCongr ej.symm) from rfl,
    ← reindex_comp,← reindex_comp,reindex_sum,hep]
  rw [show Matrix.reindex er er (1 : Matrix (Fin (I^2)) _ ℂ)=1 from (Matrix.reindexAlgEquiv ℂ ℂ er).map_one]
  rw [live_matrix_reindex,reindex_tensor,← speciesCoordinates_matrix]
  rw [reindex_inverse]
 have hw : Fintype.card (ActiveSpace D k⊕Fin I)≤
     Fintype.card (Σ v : Σ p,Fin (m p),PairDomain D (key v.1))+I^2 := by
  have hc := Fintype.card_congr e
  simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_prod] at hc
  have hh : ∀ n : ℕ,n≤n*n := by intro n; nlinarith
  rw [hc]
  simpa only [Fintype.card_sum,Fintype.card_fin] using hh (Fintype.card (ActiveSpace D k⊕Fin I))
 have hd : ∀ t,k t*T-(∑ v : Σ p,Fin (m p),(W v.1).types.count t)=d t*(dummy t).frames.length := by
  intro t
  have hs : (∑ v : Σ p,Fin (m p),(W v.1).types.count t)=∑ p,m p*(W p).types.count t := by
   rw [Fintype.sum_sigma]
   apply Finset.sum_congr rfl
   intro p hp
   change (∑ j : Fin (m p),(W p).types.count t)=_
   simp
  rw [hs]
  exact hdef t
 obtain ⟨V,hV,hcount⟩ := complete_and_pack (ν := Fin I) k (fun v : Σ p,Fin (m p)=>W v.1)
   dummy hdummy hdtype time htime hload d hkd hd (I^2) hR hw
 apply square_win_implies_finite_win _ hJ hnJ (V.reindex e)
 · rw [Word.matrix_reindex,hV]
   exact he
 · simpa [hcount] using hT

end ExactFourier.Packing

end
end

section
namespace ExactFourier.Packing

/-- Quantitative slack for the deterministic cyclic schedule, using square sectors. -/
theorem square_schedule_margin {K W G S u F L C : ℝ}
 (hK : 1≤K) (hS : 2*K≤S) (hu : L+2*C*W≤u)
 (hu0 : 0≤u) (hC : 0≤C) (hW : 0≤W)
 (hGF : G+S=2*K*W) (hF : F=(2*W-1)*u+1-L) (hFu : F≤2*W*u) :
 G*u^2+C*F≤K*u*F := by
 have hG : G=2*K*W-S := by linarith
 have he : K*u*F-G*u^2-C*F=
   (S-2*K)*u^2+K*u*(u-L-2*C*W)+2*C*W*u*(K-1)+K*u+C*(2*W*u-F) := by
  rw [hG,hF]
  ring
 have h1 : 0≤(S-2*K)*u^2 := mul_nonneg (sub_nonneg.mpr hS) (sq_nonneg u)
 have h2 : 0≤K*u*(u-L-2*C*W) := mul_nonneg
   (mul_nonneg (by linarith) hu0) (by linarith)
 have h3 : 0≤2*C*W*u*(K-1) := mul_nonneg (by positivity) (by linarith)
 have h4 : 0≤K*u := mul_nonneg (by linarith) hu0
 have h5 : 0≤C*(2*W*u-F) := mul_nonneg hC (sub_nonneg.mpr hFu)
 linarith

theorem square_inventory_parameters {K W G S h u L C : ℕ}
 (hK : 0<K) (hW : 0<W) (hh : 0<h)
 (hS : 2*K≤S) (hGS : G+S=2*K*W)
 (hdK : h∣K) (hdS : h∣S)
 (hu : L+2*C*W≤u) (huh : h<u) :
 let T := (2*W-1)*u
 let F := T+1-L
 0<F ∧ F+L-1=T ∧ T<2*(W*u) ∧
 (G*u^2 : ℝ)/(F : ℝ)+(C : ℝ)≤(K*u : ℕ) ∧
 ∃ d : ℕ,K*u<d ∧ K*u*T-G*u^2=d*h ∧ d≤K*u*T := by
 dsimp
 let T := (2*W-1)*u
 let F := T+1-L
 change 0<F ∧ F+L-1=T ∧ T<2*(W*u) ∧
  (G*u^2 : ℝ)/(F : ℝ)+(C : ℝ)≤(K*u : ℕ) ∧
  ∃ d : ℕ,K*u<d ∧ K*u*T-G*u^2=d*h ∧ d≤K*u*T
 have hu0 : 0<u := hh.trans huh
 have hLu : L≤u := (Nat.le_add_right L _).trans hu
 have hcoeff : 1≤2*W-1 := by omega
 have huT : u≤T := by simpa only [one_mul] using Nat.mul_le_mul_right u hcoeff
 have hLF : L≤T := hLu.trans huT
 have hF : F+L=T+1 := Nat.sub_add_cancel (hLF.trans (Nat.le_succ T))
 have hFp : 0<F := by omega
 have hT : T+u=2*W*u := by
  dsimp [T]
  calc
   (2*W-1)*u+u=((2*W-1)+1)*u := by ring
   _ = 2*W*u := ?_
  congr 1
  omega
 have hFu : F≤2*W*u := by omega
 have hKr : (1 : ℝ)≤K := by exact_mod_cast hK
 have hFr : (F : ℝ)=(2*(W : ℝ)-1)*u+1-L := by
  have ht : (T : ℝ)+(u : ℝ)=2*(W : ℝ)*u := by exact_mod_cast hT
  have hf : (F : ℝ)+(L : ℝ)=(T : ℝ)+1 := by exact_mod_cast hF
  nlinarith
 have hmargin : (G : ℝ)*(u : ℝ)^2+(C : ℝ)*F≤(K : ℝ)*u*F :=
  square_schedule_margin (S := (S : ℝ)) hKr (by exact_mod_cast hS) (by exact_mod_cast hu)
   (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
   (by exact_mod_cast hGS) hFr (by exact_mod_cast hFu)
 have hdiv : (G*u^2 : ℝ)/(F : ℝ)+(C : ℝ)≤(K*u : ℕ) := by
  have hh := (div_le_iff₀ (show (0 : ℝ)<F by exact_mod_cast hFp)).mpr hmargin
  simpa only [add_div,mul_div_cancel_right₀ _ (by positivity : (F : ℝ)≠0),Nat.cast_mul] using hh
 refine ⟨hFp,by omega,by nlinarith, hdiv,?_⟩
 have hKS : K≤S := by omega
 have hd : h∣S-K := Nat.dvd_sub hdS hdK
 obtain ⟨e,he⟩ := hd
 let d := e*u^2
 have hD : d*h=(S-K)*u^2 := by dsimp [d]; rw [he]; ring
 have hSK : K≤S-K := by omega
 have hlt : K*u*h<d*h := by
  rw [hD]
  have h1 : K*u*h<K*u*u := Nat.mul_lt_mul_of_pos_left huh (Nat.mul_pos hK hu0)
  have h2 : K*u*u≤(S-K)*u^2 := by
   calc K*u*u=K*u^2 := by ring
        _ ≤(S-K)*u^2 := Nat.mul_le_mul_right _ hSK
  exact h1.trans_le h2
 have hdk : K*u<d := (Nat.mul_lt_mul_right hh).mp hlt
 have hEq : G*u^2+d*h=K*u*T := by
  rw [hD]
  have heq : G+(S-K)+K=2*K*W := by omega
  have heq' := congrArg (fun n=>n*u^2) heq
  have ht' := congrArg (fun n=>K*u*n) hT
  nlinarith [heq',ht']
 refine ⟨d,hdk,?_,?_⟩
 · omega
 · have hdle : d≤d*h := by simpa using Nat.mul_le_mul_left d hh
   exact hdle.trans (by omega)

end ExactFourier.Packing

end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.InventoryValidity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
noncomputable section
namespace ExactFourier.Packing
variable {τ : Type} [Fintype τ] [DecidableEq τ]
 {D : τ→Type} [∀ t,Fintype (D t)] [∀ t,DecidableEq (D t)]
 {A : ∀ t,Matrix (D t) (D t) ℂ}

theorem inventory_card
    {τ : Type} [Fintype τ] [DecidableEq τ] {D : τ → Type} [(t : τ) → Fintype (D t)] [(t : τ) → DecidableEq (D t)] (k : τ→ℕ) (I : ℕ) :
 Fintype.card (ActiveSpace D k⊕Fin I)=(∑ t,k t*Fintype.card (D t))+I := by
 rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_sigma,Fintype.sum_sigma]
 congr 1
 apply Finset.sum_congr rfl
 intro t ht
 change (∑ j : Fin (k t),Fintype.card (D t))=_
 simp

theorem inventory_unit (hA : ∀ t,IsUnit (A t)) (k : τ→ℕ) (I : ℕ) :
 IsUnit (inventoryWithIdentity (A := A) (ν := Fin I) k) := by
 apply Matrix.isUnit_fromBlocks_zero₂₁.mpr
 refine ⟨?_,isUnit_one⟩
 exact (Pi.isUnit_iff.mpr (fun i : Inventory k=>hA i.1)).map (Matrix.blockDiagonal'RingHom (fun i : Inventory k=>D i.1) ℂ)

theorem inventory_not_monomial (hA : ∀ t,IsUnit (A t)) (k : τ→ℕ) (I : ℕ)
 (t : τ) (hk : 0<k t) (hn : ¬MonomialMatrix (A t)) :
 ¬MonomialMatrix (inventoryWithIdentity (A := A) (ν := Fin I) k) := by
 intro h
 let e : D t ↪ ActiveSpace D k⊕Fin I :=
  (Embedded.sigmaIn (β := fun i : Inventory k=>D i.1) ⟨t,⟨0,hk⟩⟩).trans Function.Embedding.inl
 have he : (inventoryWithIdentity (A := A) (ν := Fin I) k).submatrix e e=A t := by
  ext i j
  change Matrix.blockDiagonal' (fun i : Inventory k=>A i.1) ⟨⟨t,⟨0,hk⟩⟩,i⟩ ⟨⟨t,⟨0,hk⟩⟩,j⟩=A t i j
  exact Matrix.blockDiagonal'_apply_eq _ _ _ _
 apply hn
 rw [← he]
 exact h.submatrix_unit e e (he.symm ▸ hA t)

theorem exists_positive_dummy
    {τ : Type} [Fintype τ] [DecidableEq τ] {D : τ → Type} [(t : τ) → Fintype (D t)] [(t : τ) → DecidableEq (D t)] {A : (t : τ) → Matrix (D t) (D t) ℂ} (hA : ∀ t,IsUnit (A t)) (t : τ) :
 ∃ W : FramedWord D (D t),0<W.frames.length ∧ W.matrix (A := A)=1 ∧
    ∀ o : Fin W.frames.length,(W.frames.get o).type=t := by
 by_cases hn : MonomialMatrix (A t)
 · let W : Word D A (D t) := callWord t (Function.Embedding.refl _)++monoWord (A t)⁻¹ hn.inverse
   have hm : W.matrix=1 := by
    rw [Word.matrix_append,matrix_callWord,matrix_monoWord]
    have he : Embedded.matrix (Function.Embedding.refl (D t)) (A t)=A t := by
     ext i j; exact Embedded.matrix_on (Function.Embedding.refl _) _ i j
    rw [he]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hA t))
   refine ⟨W.framed,?_,(Word.matrix_framed W).trans hm,?_⟩
   · simp [W,Word.framed,callWord,monoWord,FramedWord.pre]
   · intro o
     have h : W.framed.types=[t] := by simp [W]
     have hh : (W.framed.frames.get o).type∈W.framed.types := List.mem_map.mpr ⟨_,List.get_mem _ _,rfl⟩
     simpa [h] using hh
 · obtain ⟨h,hh,hgen⟩ := PositiveGeneration.positive_generation (A t) (hA t) hn
   obtain ⟨W,hm,hc⟩ := pattern_word t (hgen 1 isUnit_one)
   have hl : W.framed.frames.length=h := by
    have hlen := congrArg List.length ((Word.types_framed W).trans hc)
    simpa [FramedWord.types] using hlen
   refine ⟨W.framed,hl.symm ▸ hh,(Word.matrix_framed W).trans hm,?_⟩
   intro o
   have ht : W.framed.types=List.replicate h t := (Word.types_framed W).trans hc
   have hmem : (W.framed.frames.get o).type∈W.framed.types := by
    exact List.mem_map.mpr ⟨_,List.get_mem _ _,rfl⟩
   rw [ht,List.mem_replicate] at hmem
   exact hmem.2

end ExactFourier.Packing

end
end

section
noncomputable section
namespace ExactFourier.Packing
variable {τ : Type} [Fintype τ] [DecidableEq τ]
 {D : τ→Type} [∀ t,Fintype (D t)] [∀ t,DecidableEq (D t)]
 {A : ∀ t,Matrix (D t) (D t) ℂ}
 {π : Type} [Fintype π] [DecidableEq π]

theorem scalable_square_win (hA : ∀ t,IsUnit (A t)) (k : τ→ℕ) (I : ℕ)
 (hk : ∀ t,0<k t) (anchor : τ) (hn : ¬MonomialMatrix (A anchor))
 (key : π→LivePair τ) (P : ∀ p,FramedWord D (PairDomain D (key p))) (m : π→ℕ)
 (hP : ∀ p,(P p).matrix (A := A)=pairMatrix (A := A) (key p))
 (hnum : ∀ s,(∑ p,if key p=s then m p else 0)=
   speciesCopies k I s.1.1*speciesCopies k I s.1.2)
 (dummy : ∀ t,FramedWord D (D t)) (hdpos : ∀ t,0<(dummy t).frames.length)
 (hdummy : ∀ t,(dummy t).matrix (A := A)=1)
 (hdtype : ∀ t (o : Fin (dummy t).frames.length),((dummy t).frames.get o).type=t)
 (S : τ→ℕ) (hS : ∀ t,2*k t≤S t)
 (hGS : ∀ t,(∑ p,m p*(P p).types.count t)+S t=
    2*k t*((∑ i,k i*Fintype.card (D i))+I))
 (hdK : ∀ t,(dummy t).frames.length∣k t) (hdS : ∀ t,(dummy t).frames.length∣S t)
 (hreservoir : 2*(∑ t,k t*Fintype.card (D t))*((∑ t,k t*Fintype.card (D t))+I)≤I^2) :
 FiniteWinStatement := by
 classical
 let W := (∑ t,k t*Fintype.card (D t))+I
 have hW : 0<W := by
  by_contra hh
  have hzero : W=0 := by omega
  have hc := inventory_not_monomial hA k I anchor (hk anchor) hn
  have hz : Fintype.card (ActiveSpace D k⊕Fin I)=0 := by
   rw [inventory_card]
   exact hzero
  let : IsEmpty (ActiveSpace D k⊕Fin I) := Fintype.card_eq_zero_iff.mp hz
  apply hc
  refine ⟨Equiv.refl _,fun _=>1,fun _=>one_ne_zero,?_⟩
  intro i
  exact isEmptyElim i
 let C := ∑ p,(P p).frames.length
 let L := C+1
 let u := L+2*C*W+(∑ t,(dummy t).frames.length)+1
 have hu : L+2*C*W≤u := by omega
 have huh : ∀ t,(dummy t).frames.length<u := by
  intro t
  have h := Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ t) (f := fun t=>(dummy t).frames.length)
  dsimp [u]
  omega
 let T := (2*W-1)*u
 let F := T+1-L
 have hp := fun t=>square_inventory_parameters (hk t) hW (hdpos t) (hS t) (hGS t) (hdK t) (hdS t) hu (huh t)
 have hF : 0<F := (hp anchor).1
 have hFT : F+L-1=T := (hp anchor).2.1
 have hTu : T<2*(W*u) := (hp anchor).2.2.1
 have hbound : ∀ t,((∑ p,m p*(P p).types.count t)*u^2 : ℝ)/(F : ℝ)+(C : ℝ)≤(k t*u : ℕ) :=
  fun t=>(hp t).2.2.2.1
 choose d hkd hdef hdle using fun t=>(hp t).2.2.2.2
 let m' := fun p=>m p*u^2
 have hcount : ∀ t,(∑ p,m' p*(P p).types.count t)=(∑ p,m p*(P p).types.count t)*u^2 := by
  intro t
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intros
  dsimp [m']
  ring
 have hL : ∀ p,(P p).frames.length≤L := by
  intro p
  exact (Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ p)).trans (Nat.le_succ C)
 let time := cyclicTime P m' F L hF hL
 have ht : ∀ v,StrictMono (time v) := cyclicTime_strict P m' F L hF hL
 have hl : ∀ s t,Fintype.card {v : Σ p,Fin (m' p) //
   (slotCall (A := A) (framedSlot (P v.1) (time v) s)).kind=some t}≤k t*u := by
  intro s t
  have hb := cyclic_slot_bound (A := A) P m' F L hF hL s t
  rw [hcount] at hb
  have hc : (∑ p,((P p).frames.length : ℝ))=(C : ℝ) := by simp [C]
  rw [hc] at hb
  simp only [Nat.cast_mul,Nat.cast_pow] at hb
  have hb' := hb.trans (hbound t)
  exact_mod_cast hb'
 have hR : ∑ t,d t*Fintype.card (D t)≤(I*u)^2 := by
  calc
   _ ≤∑ t,(k t*u*T)*Fintype.card (D t) := Finset.sum_le_sum (fun t _=>Nat.mul_le_mul_right _ (hdle t))
   _ = (∑ t,k t*Fintype.card (D t))*(u*T) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intros
    ring
   _ ≤ (∑ t,k t*Fintype.card (D t))*(u*(2*(W*u))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hTu.le)
   _ = (2*(∑ t,k t*Fintype.card (D t))*W)*u^2 := by ring
   _ ≤ I^2*u^2 := Nat.mul_le_mul_right _ hreservoir
   _ = (I*u)^2 := by ring
 refine family_square_win (fun t=>k t*u) (I*u) key P m' hP ?_ dummy hdummy hdtype time ht hl d hkd ?_ hR
   (inventory_unit hA _ _) (inventory_not_monomial hA _ _ anchor (Nat.mul_pos (hk anchor) (lt_trans (hdpos anchor) (huh anchor))) hn) ?_
 · intro s
   have he : ∀ a : Option τ,speciesCopies (fun t=>k t*u) (I*u) a=speciesCopies k I a*u := by intro a; cases a <;> rfl
   simp only [he]
   calc
    (∑ p,if key p=s then m' p else 0)=(∑ p,if key p=s then m p else 0)*u^2 := by
     rw [Finset.sum_mul]
     apply Finset.sum_congr rfl
     intro p hp
     dsimp [m']
     split_ifs <;> simp
    _ = _ := by rw [hnum]; ring
 · intro t
   rw [hcount,hFT]
   exact hdef t
 · rw [hFT]
   have hw : Fintype.card (ActiveSpace D (fun t=>k t*u)⊕Fin (I*u))=W*u := by
    rw [inventory_card]
    dsimp [W]
    rw [add_mul,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intros
    ring
   rw [hw]
   exact hTu

end ExactFourier.Packing

end
end

section
noncomputable section
namespace ExactFourier.Packing

/-- Strict comparison positivity is preserved by sufficiently fine downward rational rounding. -/
theorem integral_positive_combination {ρ τ : Type} [Fintype ρ] [Fintype τ]
 (Δ : ρ→τ→ℤ) (lam : ρ→ℝ) (hlam : ∀ r,0≤lam r)
 (hpos : ∀ t,0<∑ r,lam r*(Δ r t : ℝ)) :
 ∃ l : ρ→ℕ,∀ t,0<∑ r,(l r : ℤ)*Δ r t := by
 classical
 let s := fun t=>∑ r,lam r*(Δ r t : ℝ)
 let B := fun t=>∑ r,|(Δ r t : ℝ)|
 have hn : ∀ t,∃ n : ℕ,B t<(n : ℝ)*s t := by
  intro t
  obtain ⟨n,hn⟩ := exists_nat_gt (B t/s t)
  exact ⟨n,(div_lt_iff₀ (hpos t)).mp hn⟩
 choose n hn using hn
 let N := (∑ t,n t)+1
 have hN : ∀ t,B t<(N : ℝ)*s t := by
  intro t
  have hnt : n t≤N := by
   exact (Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ t)).trans (Nat.le_add_right _ _)
  exact (hn t).trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast hnt) (hpos t).le)
 let l := fun r=>⌊(N : ℝ)*lam r⌋₊
 refine ⟨l,?_⟩
 intro t
 have hround : ∀ r,(N : ℝ)*lam r*(Δ r t : ℝ)-|(Δ r t : ℝ)|≤(l r : ℝ)*(Δ r t : ℝ) := by
  intro r
  have hx : 0≤(N : ℝ)*lam r := mul_nonneg (Nat.cast_nonneg _) (hlam r)
  have hlo : (N : ℝ)*lam r<(l r : ℝ)+1 := Nat.lt_floor_add_one _
  have hhi : (l r : ℝ)≤(N : ℝ)*lam r := Nat.floor_le hx
  by_cases hd : 0≤(Δ r t : ℝ)
  · rw [abs_of_nonneg hd]
    have hh := mul_le_mul_of_nonneg_right (show (N : ℝ)*lam r-1≤(l r : ℝ) by linarith) hd
    nlinarith
  · have hd' : (Δ r t : ℝ)≤0 := le_of_not_ge hd
    rw [abs_of_nonpos hd']
    have hh := mul_le_mul_of_nonpos_right hhi hd'
    nlinarith
 have hs := Finset.sum_le_sum (s := Finset.univ) (fun r _=>hround r)
 have he : (∑ r,((N : ℝ)*lam r*(Δ r t : ℝ)-|(Δ r t : ℝ)|))=(N : ℝ)*s t-B t := by
  simp only [s,B,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]
 rw [he] at hs
 have hp : 0<∑ r,(l r : ℝ)*(Δ r t : ℝ) := by linarith [hN t]
 exact_mod_cast hp

end ExactFourier.Packing

end
end

section
noncomputable section
namespace ExactFourier.Packing
variable {τ : Type} [Fintype τ] [DecidableEq τ]
 {D : τ→Type} [∀ t,Fintype (D t)] [∀ t,DecidableEq (D t)]
 {A : ∀ t,Matrix (D t) (D t) ℂ}
 {ρ : Type} [Fintype ρ] [DecidableEq ρ]

theorem integer_comparison_win (hA : ∀ t,IsUnit (A t))
 (anchor : τ) (hn : ¬MonomialMatrix (A anchor))
 (c : ρ→PairComparison (A := A)) (l : ρ→ℕ)
 (hpos : ∀ t,0<∑ r,(l r : ℤ)*(c r).delta t) : FiniteWinStatement := by
 classical
 choose dummy hdpos hdm hdt using exists_positive_dummy hA
 let h := fun t=>(dummy t).frames.length
 let H := ∏ t,h t
 have hH : 0<H := Finset.prod_pos (fun t _=>hdpos t)
 have hdH : ∀ t,h t∣H := fun t=>Finset.dvd_prod_of_mem _ (Finset.mem_univ t)
 let Z := 2*(∑ r,l r)+1
 have hZ : 0<Z := by dsimp [Z]; omega
 let K := Z*H
 let B := ∑ t,Fintype.card (D t)
 let R := H*B
 let I0 := 4*R+H+1
 let I := Z*I0
 let k : τ→ℕ := fun _=>K
 let n := fun p : LivePair τ=>speciesCopies k I p.1.1*speciesCopies k I p.1.2
 let a := fun r=>Z*2*H*l r
 let s : τ→ℕ := fun t=>(∑ r,(l r : ℤ)*(c r).delta t).toNat
 have hs : ∀ t,(s t : ℤ)=∑ r,(l r : ℤ)*(c r).delta t := by
  intro t; exact Int.toNat_of_nonneg (hpos t).le
 have hsp : ∀ t : τ,(1 : ℕ)≤ s t := by
  intro t
  have hh := hpos t
  rw [← hs] at hh
  exact_mod_cast hh
 let S := fun t=>2*K*s t
 have hcap : ∀ p,(∑ r,if (c r).pair=p then a r else 0)≤n p := by
  intro p
  have hIK : K≤I := by
   dsimp [K,I,I0]
   exact Nat.mul_le_mul_left Z (by omega)
  have hmin : ∀ x : Option τ,K ≤ speciesCopies k I x := by
   intro x; cases x with
   | none => exact hIK
   | some t => exact le_rfl
  have hKK : (∑ r,a r)≤K*K := by
   have he : (∑ r,a r)=Z*2*H*(∑ r,l r) := by simp only [a,Finset.mul_sum]
   rw [he]
   have hL : 2*(∑ r,l r)≤Z*H := by
    have hz : 2*(∑ r,l r)≤Z := by dsimp [Z]; omega
    exact hz.trans (by simpa using Nat.mul_le_mul_left Z hH)
   calc
    Z*2*H*(∑ r,l r)=K*(2*(∑ r,l r)) := by dsimp [K]; ring
    _ ≤ K*(Z*H) := Nat.mul_le_mul_left _ hL
    _ = K*K := rfl
  calc
   (∑ r,if (c r).pair=p then a r else 0)≤∑ r,a r := Finset.sum_le_sum (fun r _=>by split_ifs <;> omega)
   _ ≤ K*K := hKK
   _ ≤ n p := Nat.mul_le_mul (hmin _) (hmin _)
 let m := familyMultiplicity c n a
 have hsave : ∀ t,(∑ p,m p*(familyProgram c p).types.count t)+S t=
    2*k t*((∑ i,k i*Fintype.card (D i))+I) := by
  intro t
  have he := family_saving c n a hcap t
  have hn : (∑ p,(n p : ℤ)*pairBaseline (D := D) p t)=
    (2*k t*((∑ i,k i*Fintype.card (D i))+I) : ℕ) := by
   exact_mod_cast pair_baseline_sum (D := D) k I t
  have ha : (∑ r,(a r : ℤ)*(c r).delta t)=(S t : ℤ) := by
   simp only [a,Nat.cast_mul,Nat.cast_ofNat,S]
   rw [hs]
   dsimp [K]

   simp only [Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro r hr
   ring
  rw [hn,ha] at he
  have hm : (∑ p,(m p : ℤ)*(familyProgram c p).types.count t)=
      ((∑ p,m p*(familyProgram c p).types.count t : ℕ) : ℤ) := by push_cast; rfl
  rw [hm] at he
  have hh : ((∑ p,m p*(familyProgram c p).types.count t : ℕ) : ℤ)+(S t : ℤ)=
      ((2*k t*((∑ i,k i*Fintype.card (D i))+I) : ℕ) : ℤ) := by omega
  exact_mod_cast hh
 have hR : 2*(∑ t,k t*Fintype.card (D t))*((∑ t,k t*Fintype.card (D t))+I)≤I^2 := by
  have he : (∑ t,k t*Fintype.card (D t))=Z*R := by
   simp only [k,← Finset.mul_sum]
   dsimp [K,R,B]
   ring
  rw [he]
  have hi : 2*R*(R+I0)≤I0^2 := by dsimp [I0]; nlinarith
  have hh := Nat.mul_le_mul_left (Z^2) hi
  dsimp [I]
  nlinarith only [hh]
 apply scalable_square_win hA k I (fun _=>Nat.mul_pos hZ hH) anchor hn
   (familyKey c) (familyProgram c) m (familyProgram_matrix c)
   (familyMultiplicity_key c n a hcap) dummy hdpos hdm hdt S _ hsave _ _ hR
 · intro t
   dsimp [S,k]
   simpa only [mul_one] using Nat.mul_le_mul_left (2*K) (hsp t)
 · intro t
   exact dvd_mul_of_dvd_right (hdH t) Z
 · intro t
   exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hdH t) Z) 2) (s t)

theorem positive_comparison_win (hA : ∀ t,IsUnit (A t))
 (anchor : τ) (hn : ¬MonomialMatrix (A anchor))
 (c : ρ→PairComparison (A := A)) (lam : ρ→ℝ) (hlam : ∀ r,0≤lam r)
 (hpos : ∀ t,0<∑ r,lam r*((c r).delta t : ℝ)) : FiniteWinStatement := by
 obtain ⟨l,hl⟩ := integral_positive_combination (fun r=>(c r).delta) lam hlam hpos
 exact integer_comparison_win hA anchor hn c l hl

end ExactFourier.Packing

end
end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.FiniteSeparation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
noncomputable section
namespace ExactFourier.Packing
open scoped Pointwise

/-- Finite comparison alternative, exactly the separator needed for no-win prices. -/
theorem finite_separator {ρ τ : Type} [Fintype ρ] [Fintype τ] [Nonempty τ]
 (Δ : ρ→τ→ℝ)
 (hn : ¬∃ lam : ρ→ℝ,(∀ r,0≤lam r) ∧ ∀ t,0<∑ r,lam r*Δ r t) :
 ∃ v : τ→ℝ,(∀ t,0≤v t) ∧ (∃ t,0<v t) ∧ ∀ r,∑ t,v t*Δ r t≤0 := by
 classical
 let C : Set (τ→ℝ) := {x | ∃ lam : ρ→ℝ,(∀ r,0≤lam r) ∧ x=∑ r,lam r • Δ r}
 let O : Set (τ→ℝ) := {x | ∀ t,0<x t}
 have hC : Convex ℝ C := by
  intro x hx y hy a b ha hb hab
  obtain ⟨lam,hl,rfl⟩ := hx
  obtain ⟨mu,hm,rfl⟩ := hy
  refine ⟨fun r=>a*lam r+b*mu r,fun r=>add_nonneg (mul_nonneg ha (hl r)) (mul_nonneg hb (hm r)),?_⟩
  simp [Finset.smul_sum,add_smul,smul_smul,Finset.sum_add_distrib]
 have hO : Convex ℝ O := by
  intro x hx y hy a b ha hb hab t
  change 0<a*x t+b*y t
  have h1 := mul_nonneg ha (hx t).le
  have h2 := mul_nonneg hb (hy t).le
  rcases lt_or_eq_of_le ha with hp|hp
  · exact add_pos_of_pos_of_nonneg (mul_pos hp (hx t)) h2
  · have hb' : b=1 := by linarith
    simp [← hp,hb',hy t]
 have ho : IsOpen O := by
  rw [show O=⋂ t : τ,{x : τ→ℝ | 0<x t} by ext x; simp [O]]
  exact isOpen_iInter_of_finite (fun t=>isOpen_lt continuous_const (continuous_apply t))
 have hzC : (0 : τ→ℝ)∈C := ⟨0,fun _=>le_rfl,by simp⟩
 have hzero : (0 : τ→ℝ)∉O-C := by
  rintro ⟨x,hx,y,⟨lam,hl,hy⟩,he⟩
  have heq : x=y := sub_eq_zero.mp he
  apply hn
  refine ⟨lam,hl,?_⟩
  intro t
  have hh := hx t
  rw [heq,hy] at hh
  simpa using hh
 obtain ⟨f,hf⟩ := geometric_hahn_banach_point_open (hO.sub hC) (ho.sub_right) hzero
 have hfone : 0<f (fun _ : τ=>1) := by
  simpa only [map_zero] using hf _ (show (fun _ : τ=>1)∈O-C from ⟨_,fun _=>zero_lt_one,0,hzC,by simp⟩)
 have hrep : ∀ x : τ→ℝ,f x=∑ t,x t*f (Pi.single t 1) := by
  intro x
  have he : x=∑ t,x t • Pi.single t (1 : ℝ) := by ext i; simp [Pi.single_apply]
  calc
   f x=f (∑ t,x t • Pi.single t (1 : ℝ)) := congrArg f he
   _ = _ := by simp only [map_sum,map_smul,smul_eq_mul]
 let v : τ→ℝ := fun t=>f (Pi.single t 1)
 have hval : ∀ t,0≤v t := by
  intro t
  by_contra hn
  have hv : v t<0 := lt_of_not_ge hn
  let e := -v t/(2*f (fun _ : τ=>1))
  have he : 0<e := div_pos (neg_pos.mpr hv) (mul_pos (by norm_num) hfone)
  have hp : Pi.single t (1 : ℝ)+e • (fun _ : τ=>1)∈O := by
   intro i
   change 0<(Pi.single t (1 : ℝ) : τ→ℝ) i+e*1
   have hh : 0≤(Pi.single t (1 : ℝ) : τ→ℝ) i := by simp only [Pi.single_apply]; split_ifs <;> norm_num
   simpa only [mul_one] using add_pos_of_nonneg_of_pos hh he
  have hh := hf _ (show Pi.single t (1 : ℝ)+e • (fun _ : τ=>1)∈O-C from ⟨_,hp,0,hzC,by simp⟩)
  simp only [map_zero,map_add,map_smul,smul_eq_mul] at hh
  have heq : e*f (fun _ : τ=>1)= -v t/2 := by dsimp [e]; field_simp
  rw [heq] at hh
  change 0<v t+(-v t/2) at hh
  linarith
 have hnonzero : ∃ t,0<v t := by
  by_contra hn
  push Not at hn
  have hv : ∀ t,v t=0 := fun t=>le_antisymm (hn t) (hval t)
  rw [hrep] at hfone
  change ∀ t,f (Pi.single t 1)=0 at hv
  simp only [hv,mul_zero,Finset.sum_const_zero] at hfone
  exact lt_irrefl _ hfone
 refine ⟨v,hval,hnonzero,?_⟩
 intro r
 have hr : Δ r∈C := by
  refine ⟨Pi.single r 1,fun i=>by simp only [Pi.single_apply]; split_ifs <;> norm_num,?_⟩
  simp [Pi.single_apply]
 have hle : f (Δ r)≤0 := by
  by_contra hn
  have hd : 0<f (Δ r) := lt_of_not_ge hn
  let e := f (Δ r)/(2*f (fun _ : τ=>1))
  have he : 0<e := div_pos hd (mul_pos (by norm_num) hfone)
  have hp : e • (fun _ : τ=>1)∈O := by intro t; simpa using he
  have hh := hf _ (show e • (fun _ : τ=>1)-Δ r∈O-C from ⟨_,hp,_,hr,rfl⟩)
  simp only [map_zero,map_sub,map_smul,smul_eq_mul] at hh
  have heq : e*f (fun _ : τ=>1)= f (Δ r)/2 := by dsimp [e]; field_simp
  rw [heq] at hh
  linarith
 rw [hrep] at hle
 simpa only [v,mul_comm] using hle

end ExactFourier.Packing

end
end

section
noncomputable section
namespace ExactFourier.Packing
variable {τ : Type} [Fintype τ] [DecidableEq τ]
 {D : τ→Type} [∀ t,Fintype (D t)] [∀ t,DecidableEq (D t)]
 {A : ∀ t,Matrix (D t) (D t) ℂ}
 {ρ : Type} [Fintype ρ] [DecidableEq ρ]

theorem no_win_separator (hno : ¬FiniteWinStatement) (hA : ∀ t,IsUnit (A t))
 (u : τ) (hn : ¬MonomialMatrix (A u)) (c : ρ→PairComparison (A := A)) :
 ∃ v : τ→ℝ,(∀ t,0≤v t) ∧ (∃ t,0<v t) ∧
 ∀ r,pairPrice (D := D) v (c r).pair≤(c r).word.weight v := by
 let : Nonempty τ := ⟨u⟩
 obtain ⟨v,hv,hvn,hc⟩ := finite_separator (fun r t=>((c r).delta t : ℝ)) (by
  rintro ⟨lam,hl,hp⟩
  exact hno (positive_comparison_win hA u hn c lam hl hp))
 exact ⟨v,hv,hvn,fun r=>(comparison_ineq v (c r)).mp (hc r)⟩

theorem finite_prices (hno : ¬FiniteWinStatement) (hA : ∀ t,IsUnit (A t))
 (u : τ) (hn : ¬MonomialMatrix (A u)) (c : ρ→PairComparison (A := A))
 (C : τ→ℕ) (upper : ∀ t,Word D A (D t)) (hu : ∀ t,(upper t).matrix=A t)
 (hcost : ∀ t (p : τ→ℝ),(upper t).weight p=(C t : ℝ)*p u) :
 ∃ p : τ→ℝ,(∀ t,0≤p t ∧ p t≤C t) ∧ p u=1 ∧
 ∀ r,pairPrice (D := D) p (c r).pair≤(c r).word.weight p := by
 let cc : ρ⊕τ→PairComparison (A := A) := Sum.elim c (fun t=>singleComparison t (upper t) (hu t))
 obtain ⟨v,hv,⟨t,ht⟩,hc⟩ := no_win_separator hno hA u hn cc
 have hub : ∀ t,v t≤(C t : ℝ)*v u := by
  intro t
  have hh := hc (Sum.inr t)
  change pairPrice (D := D) v (singleComparison t (upper t) (hu t)).pair≤
   (singleComparison t (upper t) (hu t)).word.weight v at hh
  rw [singleComparison_price,singleComparison_weight,hcost] at hh
  exact hh
 have hvu : 0<v u := by
  by_contra hh
  have he : v u=0 := le_antisymm (le_of_not_gt hh) (hv u)
  have h := hub t
  rw [he,mul_zero] at h
  exact (not_lt_of_ge h) ht
 let p : τ→ℝ := fun t=>v t/v u
 refine ⟨p,?_,by dsimp [p]; exact div_self hvu.ne',?_⟩
 · intro t
   refine ⟨div_nonneg (hv t) hvu.le,?_⟩
   exact (div_le_iff₀ hvu).mpr (hub t)
 · intro r
   apply (comparison_ineq p (c r)).mp
   simp only [p,div_mul_eq_mul_div,← Finset.sum_div]
   exact div_nonpos_of_nonpos_of_nonneg ((comparison_ineq v (c r)).mpr (hc (Sum.inl r))) hvu.le

end ExactFourier.Packing

end
end

section
noncomputable section
namespace ExactFourier.Packing

theorem finite_global_prices (hno : ¬FiniteWinStatement) (Q : Finset GlobalComparison) :
 ∃ p : GMatrix→ℝ,(∀ g,0≤p g ∧ p g≤g.upperCost) ∧ p shearG=1 ∧
 ∀ c∈Q,c.holds p := by
 classical
 let s : Finset GMatrix := insert shearG (Q.biUnion fun c=>Finset.univ.image c.family)
 have hs : ∀ c∈Q,∀ t,c.family t∈s := by
  intro c hc t
  apply Finset.mem_insert_of_mem
  exact Finset.mem_biUnion.mpr ⟨c,hc,Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩⟩
 let D : s→Type := fun g=>g.val.domain
 let A : ∀ g,Matrix (D g) (D g) ℂ := fun g=>g.val.mat
 let u : s := ⟨shearG,Finset.mem_insert_self _ _⟩
 let f : ∀ c : Q,Fin c.val.num→s := fun c t=>⟨c.val.family t,hs c.val c.property t⟩
 let cmp : Q→PairComparison (A := A) := fun c=>c.val.comparison.rename (f c)
   (fun _=>Equiv.refl _) (fun _=>rfl)
 let upper : ∀ g : s,Word D A (D g) := fun g=>g.val.upperWord.rename (fun _:Unit=>u) (fun _=>Equiv.refl _)
 have hu : ∀ g,(upper g).matrix=A g := by
  intro g
  exact (Word.matrix_rename (D := fun _:Unit=>Fin 2) (A := fun _=>shearU)
    (E := D) (B := A) (fun _:Unit=>u) (fun _=>Equiv.refl _)
    (fun _=>rfl) g.val.upperWord).trans g.val.upperWord_matrix
 have hcost : ∀ g (p : s→ℝ),(upper g).weight p=(g.val.upperCost : ℝ)*p u := by
  intro g p
  exact (Word.weight_rename (D := fun _:Unit=>Fin 2) (A := fun _=>shearU)
    (E := D) (B := A) (fun _:Unit=>u) (fun _=>Equiv.refl _) p g.val.upperWord).trans
    (g.val.upperWord_weight (p∘fun _:Unit=>u))
 obtain ⟨v,hv,hvu,hc⟩ := finite_prices hno (fun g : s=>g.val.unit) u shearU_not_monomial
  cmp (fun g=>g.val.upperCost) upper hu hcost
 let p : GMatrix→ℝ := fun g=>if hg:g∈s then v ⟨g,hg⟩ else 0
 have hp : ∀ g : s,p g.val=v g := by intro g; simp [p,g.property]
 refine ⟨p,?_,?_,?_⟩
 · intro g
   by_cases hg:g∈s
   · simpa [p,hg] using hv ⟨g,hg⟩
   · simp [p,hg]
 · exact (hp u).trans hvu
 · intro c hcQ
   let c' : Q := ⟨c,hcQ⟩
   have hh := (PairComparison.rename_ineq (E := D) (B := A) (f c')
     (fun _=>Equiv.refl _) (fun _=>rfl) c'.val.comparison v).mp (hc c')
   have hf : p∘c.family=v∘f c' := by
    funext t
    exact hp (f c' t)
   change pairPrice (p∘c.family) c.comparison.pair≤c.comparison.word.weight (p∘c.family)
   rw [hf]
   exact hh

theorem global_prices_exist (hno : ¬FiniteWinStatement) :
 ∃ p : GMatrix→ℝ,(∀ g,0≤p g ∧ p g≤g.upperCost) ∧ p shearG=1 ∧ GlobalConstraints p := by
 let K : Set (GMatrix→ℝ) := {p|(∀ g,0≤p g ∧ p g≤g.upperCost) ∧ p shearG=1}
 have hK : IsCompact K := by
  have hP : IsCompact {p : GMatrix→ℝ|∀ g,p g∈Set.Icc 0 (g.upperCost : ℝ)} :=
   isCompact_pi_infinite (fun _=>isCompact_Icc)
  exact hP.inter_right (isClosed_eq (continuous_apply shearG) continuous_const)
 have hh := hK.inter_iInter_nonempty (fun c : GlobalComparison=>{p|c.holds p})
  (fun c=>c.closed) (by
   intro Q
   obtain ⟨p,hp,hu,hc⟩ := finite_global_prices hno Q
   refine ⟨p,⟨hp,hu⟩,?_⟩
   simpa only [Set.mem_iInter,Set.mem_ofPred_eq] using hc)
 obtain ⟨p,hp,hc⟩ := hh
 exact ⟨p,hp.1,hp.2,by intro c; exact Set.mem_iInter.mp hc c⟩
end ExactFourier.Packing

end
end

section
noncomputable section
namespace ExactFourier.Packing

theorem GlobalConstraints.reindex_le {p : GMatrix→ℝ} (hp : GlobalConstraints p)
 (a b : GMatrix) (e : a.domain≃b.domain) (he : Matrix.reindex e e a.mat=b.mat) :
 p b≤p a := by
 let f : Bool→GMatrix := fun t=>cond t b a
 let D : Bool→Type := fun t=>(f t).domain
 let A : ∀ t,Matrix (D t) (D t) ℂ := fun t=>(f t).mat
 let W : Word D A (D true) := callWord false e.toEmbedding
 have hW : W.matrix=A true := by
  rw [matrix_callWord,Embedded.matrix_equiv]
  exact he
 have hh := hp.apply f (singleComparison true W hW)
 rw [singleComparison_price,singleComparison_weight] at hh
 change p b≤Word.weight (p∘f) W at hh
 simpa [W,Word.weight,f] using hh

theorem GlobalConstraints.reindex {p : GMatrix→ℝ} (hp : GlobalConstraints p)
 (a b : GMatrix) (e : a.domain≃b.domain) (he : Matrix.reindex e e a.mat=b.mat) :
 p b=p a := by
 apply le_antisymm (hp.reindex_le a b e he)
 apply hp.reindex_le b a e.symm
 rw [← he,ExactFourier.reindex_inverse]
end ExactFourier.Packing

end
end

section
noncomputable section
namespace ExactFourier.Packing

theorem rawValue_unit (p : GMatrix→ℝ) {α : Type} [Fintype α] [DecidableEq α]
 (M : Matrix α α ℂ) (hM : IsUnit M) : rawValue p M=p (GMatrix.of M hM) := by
 simp only [rawValue,dite_eq_left hM]

theorem rawPrice_exists (hno : ¬FiniteWinStatement) : Nonempty RawPrice := by
 obtain ⟨p,hp,hu,hc⟩ := global_prices_exist hno
 refine ⟨{value:=rawValue p,nonneg:=?_,comparison:=?_,normalized:=?_}⟩
 · intro α _ _ M hM
   rw [rawValue_unit p M hM]
   exact (hp _).1
 · intro τ _ _ D _ _ A hA c
   let f : τ→GMatrix := fun t=>GMatrix.of (A t) (hA t)
   let cc : PairComparison (D := fun t=>(f t).domain) (A := fun t=>(f t).mat) :=
    c.rename id (fun t=>Fintype.equivFin (D t)) (fun _=>rfl)
   have hh := (PairComparison.rename_ineq (E := fun t=>(f t).domain)
    (B := fun t=>(f t).mat) id (fun t=>Fintype.equivFin (D t))
    (fun _=>rfl) c (p∘f)).mp (hc.apply f cc)
   have he : (fun t=>rawValue p (A t))=(p∘f)∘id := by
    funext t; exact rawValue_unit p _ _
   rw [he]
   exact hh
 · rw [rawValue_unit p shearU shearU_unit]
   exact (hc.reindex shearG (GMatrix.of shearU shearU_unit) (Fintype.equivFin (Fin 2)) rfl).trans hu

end ExactFourier.Packing

end
end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.RawPositive
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier.BasisExchange
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem rows_insert (K : Matrix ι ι ℂ) (H : Finset ι) (j : ι) (hj : j∉H) :
    (rows K H).updateRow j (rows K Hᶜ j)=rows K (insert j H) ∧
    (rows K Hᶜ).updateRow j (rows K H j)=rows K (insert j H)ᶜ := by
  constructor <;> ext a b
  all_goals
    by_cases ha : a=j
    · subst a; simp [rows,Matrix.updateRow_apply,hj]
    · simp [rows,Matrix.updateRow_apply,ha]

theorem price_many (p : MatrixPrice) (K : Matrix ι ι ℂ)
    (hU : ∀ H : Finset ι,IsUnit (rows K H)) (H : Finset ι) :
    p.value (rows K Hᶜ*(rows K H)⁻¹)=p.value K := by
  induction H using Finset.induction_on with
  | empty =>
    have he : rows K ∅=1 := by ext i j; simp [rows]
    have hu : rows K Finset.univ=K := by ext i j; simp [rows]
    simp only [Finset.compl_empty,he,hu,inv_one,mul_one]
  | @insert j H hj ih =>
    have he := BasisExchange.price p (rows K H) (rows K Hᶜ) j (hU H) (hU Hᶜ)
      (by rw [(rows_insert K H j hj).1]; exact hU _) (by rw [(rows_insert K H j hj).2]; exact hU _)
    rw [(rows_insert K H j hj).1,(rows_insert K H j hj).2] at he
    exact he.trans ih

variable [LinearOrder ι]

theorem rows_unit (K : Matrix ι ι ℂ) (hl : K.IsLowerTriangular)
    (hd : ∀ i,K i i=1) (H : Finset ι) : IsUnit (rows K H) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  have hl' : (rows K H).IsLowerTriangular := by
    intro i j hij
    by_cases hi : i∈H
    · simp [rows,hi,hl hij]
    · have hij' : i<j := hij
      simp [rows,hi,ne_of_lt hij']
  rw [Matrix.det_of_isLowerTriangular _ hl']
  simp [rows,hd]

theorem price_triangular (p : MatrixPrice) (K : Matrix ι ι ℂ) (hl : K.IsLowerTriangular)
    (hd : ∀ i,K i i=1) (H : Finset ι) :
    p.value (rows K Hᶜ*(rows K H)⁻¹)=p.value K :=
  price_many p K (rows_unit K hl hd) H

end ExactFourier.BasisExchange

end

section
noncomputable section
namespace ExactFourier.SignedBits
open scoped Matrix Kronecker

theorem D_square (m : ℕ) : D m*D m=0 := by
  induction m with
  | zero => simp [D]
  | succ m ih => simp [D,Matrix.fromBlocks_multiply,ih]

theorem T_inv_mul (m : ℕ) : (1-D m)*T m=1 := by
  rw [T,mul_add,sub_mul,sub_mul,one_mul,one_mul,mul_one,D_square]
  abel

theorem T_unit (m : ℕ) : IsUnit (T m) :=
  by
    rw [isUnit_iff_exists_inv']
    exact ⟨1-D m,T_inv_mul m⟩

theorem T_inv (m : ℕ) : (T m)⁻¹=1-D m := Matrix.inv_eq_left_inv (T_inv_mul m)

theorem D_lower (m : ℕ) : (D m).IsLowerTriangular := by
  induction m with
  | zero => intro i j hij; rfl
  | succ m ih =>
    intro i j hij
    change (toLex i : Bits m ⊕ₗ Bits m) < toLex j at hij
    rcases i with i|i <;> rcases j with j|j
    · have hh : i<j := Sum.Lex.inl_lt_inl_iff.mp hij
      exact ih hh
    · rfl
    · exact False.elim (Sum.Lex.not_inr_lt_inl hij)
    · change -(D m i j)=0
      have hh : i<j := Sum.Lex.inr_lt_inr_iff.mp hij
      rw [ih hh,neg_zero]

theorem D_diag (m : ℕ) : ∀ i,D m i i=0 := by
  induction m with
  | zero => intro i; rfl
  | succ m ih => intro i; rcases i with i|i <;> simp [D,ih]

theorem T_lower (m : ℕ) : (T m).IsLowerTriangular := by
  intro i j hij
  have h : i<j := hij
  simp [T,ne_of_lt h,D_lower m hij]

theorem T_diag (m : ℕ) : ∀ i,T m i i=1 := by simp [T,D_diag]

theorem T_succ (m : ℕ) : T (m+1)=Matrix.fromBlocks (T m) 0 1 (T m)⁻¹ := by
  rw [T_inv]
  ext i j; rcases i with i|i <;> rcases j with j|j <;>
    simp [T,D,Matrix.one_apply,Matrix.fromBlocks,sub_eq_add_neg]

end ExactFourier.SignedBits

end
end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.SignedPrice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
noncomputable section
namespace ExactFourier.SignedBits
open scoped Matrix Kronecker

attribute [local instance] OAI.ExactFourier.SignedBits.instLinearOrderSumBits
attribute [local instance] OAI.ExactFourier.SignedBits.instLTSumBits
theorem start_lower (m : ℕ) : (start m).IsLowerTriangular := by
  intro i j hij
  change (toLex i : Bits m ⊕ₗ Bits m) < toLex j at hij
  rcases i with i|i <;> rcases j with j|j
  · have hh : i<j := Sum.Lex.inl_lt_inl_iff.mp hij
    exact T_lower m hh
  · rfl
  · exact False.elim (Sum.Lex.not_inr_lt_inl hij)
  · have hh : i<j := Sum.Lex.inr_lt_inr_iff.mp hij
    exact T_lower m hh

theorem start_diag (m : ℕ) : ∀ i,start m i i=1 := by
  intro i; rcases i with i|i <;> simp [start,T_diag]

theorem input_rows (m : ℕ) : BasisExchange.rows (start m) (bottom m)=oldInputs m := by
  ext i j; rcases i with i|i <;> rcases j with j|j <;>
    simp [BasisExchange.rows,start,oldInputs,bottom,Matrix.one_apply]

theorem output_rows (m : ℕ) : BasisExchange.rows (start m) (bottom m)ᶜ=oldOutputs m := by
  ext i j; rcases i with i|i <;> rcases j with j|j <;>
    simp [BasisExchange.rows,start,oldOutputs,bottom,Matrix.one_apply]

theorem transition_solve (m : ℕ) : transition m*oldInputs m=oldOutputs m := by
  simp [transition,oldInputs,oldOutputs,Matrix.fromBlocks_multiply,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (T_unit m))]

theorem transition_eq (m : ℕ) : transition m=oldOutputs m*(oldInputs m)⁻¹ := by
  have hU : IsUnit (oldInputs m) := Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one,T_unit m⟩
  rw [← transition_solve,Matrix.mul_nonsing_inv_cancel_right _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hU)]

theorem zdiag_monomial (m : ℕ) : MonomialMatrix (zdiag m) := by
  apply MonomialMatrix.diagonal
  intro i; rcases i with i|i <;> norm_num

theorem transition_sign (m : ℕ) : zdiag m*transition m*zdiag m=T (m+1) := by
  rw [T_succ]
  ext i j; rcases i with i|i <;> rcases j with j|j <;>
    simp [zdiag,transition,Matrix.diagonal_mul,Matrix.mul_diagonal]

theorem start_tensor (m : ℕ) : start m=Matrix.reindex (twoProdEquiv (Bits m)) (twoProdEquiv (Bits m))
    (Matrix.transvection (1 : Fin 2) 0 (1 : ℂ)⊗ₖT m) := by
  ext i j; rcases i with i|i <;> rcases j with j|j <;>
    simp [start,Matrix.reindex_apply,twoProdEquiv,Matrix.transvection,Matrix.single]

theorem price_step (p : MatrixPrice) (m : ℕ) :
    p.value (T (m+1))=2^m+2*p.value (T m) := by
  have hp := BasisExchange.price_triangular p (start m) (start_lower m) (start_diag m) (bottom m)
  rw [input_rows,output_rows,← transition_eq] at hp
  have hW : IsUnit (transition m) := Matrix.isUnit_fromBlocks_zero₁₂.mpr
    ⟨T_unit m,Matrix.isUnit_nonsing_inv_iff.mpr (T_unit m)⟩
  have hm := p.monomial (transition m) (zdiag m) (zdiag m) hW (zdiag_monomial m) (zdiag_monomial m)
  rw [transition_sign,hp,start_tensor,p.reindex _ _ (TensorTools.unit_tensor _ _
      (MatrixPrice.transvection_isUnit _ _ (by decide) _) (T_unit m)),
    p.tensor _ _ (MatrixPrice.transvection_isUnit _ _ (by decide) _) (T_unit m),p.normalized,bits_card] at hm
  norm_num at hm
  exact hm

theorem price (p : MatrixPrice) (m : ℕ) :
    2*p.value (T m)=(m : ℝ)*2^m := by
  induction m with
  | zero => simp [T,D,p.one]
  | succ m ih => rw [price_step,pow_succ]; push_cast; nlinarith

end ExactFourier.SignedBits

end
end

section
noncomputable section
namespace ExactFourier.SignedBits
open scoped Matrix Kronecker

theorem J_commute (m : ℕ) (b : Bool) :
    J m b*D m=(if b then -(D m).transpose else (D m).transpose)*J m b := by
  induction m generalizing b with
  | zero => simp [J,D]
  | succ m ih =>
    cases b <;>
      simp [J,D,Matrix.fromBlocks_multiply,Matrix.fromBlocks_transpose,ih true,ih false,Matrix.fromBlocks_neg]

theorem J_sign (m : ℕ) (b : Bool) : ∃ s : ℂ,s*s=1 ∧ (J m b).transpose=s•J m b := by
  induction m generalizing b with
  | zero => exact ⟨1,by simp,by simp [J]⟩
  | succ m ih =>
    cases b
    · obtain ⟨s,hs,he⟩ := ih true
      refine ⟨s,hs,?_⟩
      simp [J,Matrix.fromBlocks_transpose,he,Matrix.fromBlocks_smul]
    · obtain ⟨s,hs,he⟩ := ih false
      refine ⟨-s,by simpa using hs,?_⟩
      simp [J,Matrix.fromBlocks_transpose,he,Matrix.fromBlocks_smul,Matrix.fromBlocks_neg]

theorem offDiagonal_monomial {α : Type} [DecidableEq α]
    {A : Matrix α α ℂ} (hA : MonomialMatrix A) (s : ℂ) (hs : s≠0) :
    MonomialMatrix (Matrix.fromBlocks 0 A (s•A) 0) := by
  obtain ⟨σ,d,hd,ha⟩ := hA
  let e : Equiv.Perm (α⊕α) := (Equiv.sumCongr σ σ).trans (Equiv.sumComm α α)
  refine ⟨e,Sum.elim (fun i => s*d i) d,?_,?_⟩
  · intro j; cases j <;> simp [hd,hs]
  · intro i j; rcases i with i|i <;> rcases j with j|j <;>
      simp [Matrix.fromBlocks,ha,e,mul_ite]

theorem J_monomial (m : ℕ) (b : Bool) : MonomialMatrix (J m b) := by
  induction m generalizing b with
  | zero => exact MonomialMatrix.one
  | succ m ih =>
    cases b
    · simpa [J] using offDiagonal_monomial (ih true) 1 one_ne_zero
    · simpa [J] using offDiagonal_monomial (ih false) (-1) (neg_ne_zero.mpr one_ne_zero)

theorem Gamma_square (m : ℕ) : Gamma m*Gamma m=1 := by
  simp [Gamma,Matrix.fromBlocks_multiply,D_square,← Matrix.fromBlocks_one]
theorem Gamma_unit (m : ℕ) : IsUnit (Gamma m) := by
  rw [isUnit_iff_exists_inv']; exact ⟨Gamma m,Gamma_square m⟩

theorem Gamma_symmetry (m : ℕ) : J (m+1) false*Gamma m=(Gamma m).transpose*J (m+1) false := by
  simp [J,Gamma,Matrix.fromBlocks_multiply,Matrix.fromBlocks_transpose,J_commute m true]

theorem D_star (m : ℕ) : ∀ i j,star (D m i j)=D m i j := by
  induction m with
  | zero => simp [D]
  | succ m ih =>
    intro i j; rcases i with i|i <;> rcases j with j|j <;>
      simp [D,Matrix.one_apply,ih]

theorem J_star (m : ℕ) (b : Bool) : ∀ i j,star (J m b i j)=J m b i j := by
  induction m generalizing b with
  | zero => simp [J]
  | succ m ih =>
    cases b <;> intro i j <;> rcases i with i|i <;> rcases j with j|j <;>
      simp [J,ih]

theorem Gamma_star (m : ℕ) : ∀ i j,star (Gamma m i j)=Gamma m i j := by
  intro i j; rcases i with i|i <;> rcases j with j|j <;>
    simp [Gamma,D_star,Matrix.one_apply]

end ExactFourier.SignedBits

end
end

section
noncomputable section
namespace ExactFourier
open scoped Kronecker
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem nnz_add_le (A B : Matrix α β ℂ) : nnz (A+B)≤nnz A+nnz B := by
  apply (Finset.card_le_card (show support (A+B)⊆support A∪support B from ?_)).trans (Finset.card_union_le _ _)
  intro ij hij
  simp only [mem_support,Matrix.add_apply] at hij
  simp only [Finset.mem_union,mem_support]
  by_contra h
  push Not at h
  exact hij (by simp [h.1,h.2])

theorem nnz_sub_le (A B : Matrix α β ℂ) : nnz (A-B)≤nnz A+nnz B := by
  simpa [sub_eq_add_neg] using nnz_add_le A (-B)

theorem nnz_kronecker
    {α : Type} {β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (A : Matrix α α ℂ) (B : Matrix β β ℂ) : nnz (A⊗ₖB)=nnz A*nnz B := by
  classical
  let e : (α×α)×(β×β) ≃ (α×β)×(α×β) := Equiv.prodProdProdComm α α β β
  have he : support (A⊗ₖB)=(support A×ˢsupport B).map e.toEmbedding := by
    ext ⟨⟨i,k⟩,⟨j,l⟩⟩
    simp [support,e,Equiv.prodProdProdComm_apply]
  rw [nnz,he,Finset.card_map,Finset.card_product]
  rfl

theorem nnz_monomial_mul (A B : Matrix α α ℂ) (hA : MonomialMatrix A) : nnz (A*B)=nnz B := by
  classical
  obtain ⟨σ,d,hd,hA⟩ := hA
  have he (i j : α) : (A*B) (σ i) j=d i*B i j := by
    rw [Matrix.mul_apply]
    simp_rw [hA]
    simp
  let e : α×α ≃ α×α := σ.prodCongr (Equiv.refl α)
  have hs : support (A*B)=(support B).map e.toEmbedding := by
    ext ij
    obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective ij
    simp [e,he,hd]
  rw [nnz,hs,Finset.card_map]; rfl

end ExactFourier

end
end

section
noncomputable section
namespace ExactFourier
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem nnz_sum
    {α : Type} {β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (A : Matrix α β ℂ) : nnz A=∑ i,∑ j,if A i j=0 then 0 else 1 := by
  rw [nnz,Finset.card_eq_sum_ones]
  simp only [support,Finset.sum_filter,Fintype.sum_prod_type,ite_not]

theorem nnz_fromBlocks (A : Matrix α α ℂ) (B : Matrix α β ℂ)
    (C : Matrix β α ℂ) (D : Matrix β β ℂ) :
    nnz (Matrix.fromBlocks A B C D)=nnz A+nnz B+nnz C+nnz D := by
  simp [nnz_sum,Fintype.sum_sum_type,Finset.sum_add_distrib,add_assoc,add_left_comm]
  rfl

namespace SignedBits

theorem D_count (m : ℕ) : 2*nnz (D m)=m*2^m := by
  induction m with
  | zero => simp [D]
  | succ m ih =>
    rw [D,nnz_fromBlocks,nnz_zero,nnz_one,nnz_neg,bits_card]
    rw [pow_succ]
    nlinarith

theorem Gamma_count (m : ℕ) : nnz (Gamma m)=(m+2)*2^m := by
  rw [Gamma,nnz_fromBlocks,nnz_one,nnz_neg,bits_card]
  have hh := D_count m
  nlinarith

end SignedBits
end ExactFourier

end
end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.SymmetricLaplacian
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
noncomputable section
namespace ExactFourier.SymLap
open scoped Kronecker
variable {α : Type} [Fintype α] [DecidableEq α]

theorem tensor_square (G : Matrix α α ℂ) (hG : G*G=1) : tensor G*tensor G=1 := by
  rw [tensor,← Matrix.mul_kronecker_mul,hG,Matrix.one_kronecker_one]

theorem lap_factor (G : Matrix α α ℂ) (hG : G*G=1) :
    lap G=(G⊗ₖ(1 : Matrix α α ℂ))*(1-tensor G) := by
  rw [mul_sub,mul_one,tensor,← Matrix.mul_kronecker_mul,hG,one_mul]
  rfl

theorem lap_kill (G : Matrix α α ℂ) (hG : G*G=1) : lap G*(1+tensor G)=0 := by
  rw [lap_factor G hG]
  have hm := tensor_square G hG
  calc
    _ = (G⊗ₖ(1 : Matrix α α ℂ))*(1-tensor G*tensor G) := by noncomm_ring
    _ = 0 := by rw [hm,sub_self,mul_zero]

theorem symmetric (G J : Matrix α α ℂ) (s : ℂ) (hs : s*s=1)
    (hJ : J.transpose=s•J) (hc : J*G=G.transpose*J) : (symmetrized G J).IsSymm := by
  change (symmetrized G J).transpose=symmetrized G J
  have hJJ : (J⊗ₖJ).transpose=J⊗ₖJ := by
    rw [← Matrix.kroneckerMap_transpose,hJ,Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,hs,one_smul]
  have hh : (lap G).transpose*(J⊗ₖJ)=(J⊗ₖJ)*lap G := by
    simp only [lap,Matrix.transpose_sub,← Matrix.kroneckerMap_transpose,Matrix.transpose_one,
      sub_mul,mul_sub,← Matrix.mul_kronecker_mul,one_mul,mul_one,← hc]
  rw [symmetrized,Matrix.transpose_mul,hJJ,hh]

theorem real_entries (G J : Matrix α α ℂ) (hG : ∀ i j,star (G i j)=G i j)
    (hJ : ∀ i j,star (J i j)=J i j) : ∀ i j,star (symmetrized G J i j)=symmetrized G J i j := by
  intro i j
  change (starRingEnd ℂ) (symmetrized G J i j)=symmetrized G J i j
  have hg : ∀ i j,(starRingEnd ℂ) (G i j)=G i j := hG
  have hj : ∀ i j,(starRingEnd ℂ) (J i j)=J i j := hJ
  simp only [symmetrized,Matrix.mul_apply,lap,Matrix.sub_apply,Matrix.kroneckerMap_apply,
    Matrix.one_apply, map_sum, map_mul, map_sub, apply_ite, map_one, map_zero, hg,hj]

theorem support_bound (G J : Matrix α α ℂ) (hJ : MonomialMatrix J) :
    nnz (symmetrized G J)≤2*nnz G*Fintype.card α := by
  rw [symmetrized,nnz_monomial_mul _ _ (hJ.tensor hJ)]
  have hh := nnz_sub_le (G⊗ₖ(1 : Matrix α α ℂ)) ((1 : Matrix α α ℂ)⊗ₖG)
  rw [nnz_kronecker,nnz_kronecker,nnz_one] at hh
  change nnz (lap G)≤_ at hh
  nlinarith [hh]

end ExactFourier.SymLap

end
end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.SparseSpectral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
noncomputable section
namespace ExactFourier.SymLap
open scoped Kronecker
variable {α : Type} [Fintype α] [DecidableEq α]

theorem relations (G J R T : Matrix α α ℂ) (M A : Matrix α α ℂ)
    (hJ : IsUnit J) (hG : IsUnit G) (hA : A=J*G*(1-M))
    (hs : A.IsSymm) (hk : A*(1+M)=0) (hp : A*(1+R)=0) (hm : 1-R=A*T) :
    M*(1+R)=1+R ∧ M.transpose*(1-R)=-(1-R) := by
  have hl : (1-M)*(1+R)=0 := by
    apply (hJ.mul hG).mul_left_cancel
    rw [← mul_assoc,← hA,hp,mul_zero]
  have hrt : (1+M.transpose)*A=0 := by
    have ht := congrArg Matrix.transpose hk
    simpa [Matrix.transpose_mul,Matrix.transpose_add,hs.eq] using ht
  constructor
  · rw [sub_mul,one_mul,sub_eq_zero] at hl
    exact hl.symm
  · have ht : (1+M.transpose)*(1-R)=0 := by rw [hm,← mul_assoc,hrt,zero_mul]
    rw [add_mul,one_mul] at ht
    exact eq_neg_of_add_eq_zero_right ht

theorem exists_tensor_reflection (p : MatrixPrice) (G J : Matrix α α ℂ)
    (hG : G*G=1) (hJ : MonomialMatrix J)
    (s : ℂ) (hs : s*s=1) (ht : J.transpose=s•J) (hc : J*G=G.transpose*J)
    (hrG : ∀ i j,star (G i j)=G i j) (hrJ : ∀ i j,star (J i j)=J i j) :
    ∃ R : Matrix (α×α) (α×α) ℂ, R*R=1 ∧ R.IsSymm ∧
      tensor G*(1+R)=1+R ∧ (tensor G).transpose*(1-R)=-(1-R) ∧
      p.value R≤(3:ℝ)/4*(2*nnz G*Fintype.card α)+2*(Fintype.card α)^2 := by
  let ord := LinearOrder.lift' (Fintype.equivFin (α×α)) (Fintype.equivFin (α×α)).injective
  let deq : DecidableEq (α×α) := inferInstance
  let : LinearOrder (α×α) := { ord with
    toDecidableEq := deq
    compare := fun a b => @compareOfLessAndEq _ a b ord.toLT (ord.toDecidableLT a b) deq
    compare_eq_compareOfLessAndEq := by intro a b; rfl }
  let A := symmetrized G J
  have hAs : A.IsSymm := symmetric G J s hs ht hc
  obtain ⟨R,T,hR,hrs,hp,hm,hpr⟩ := SparseReflection.exists_reflection_nnz p A hAs
    (real_entries G J hrG hrJ)
  have huG : IsUnit G := isUnit_iff_exists_inv'.mpr ⟨G,hG⟩
  have huJ := MonomialMatrix.unit J hJ
  have hfactor : A=(J⊗ₖJ)*(G⊗ₖ(1 : Matrix α α ℂ))*(1-tensor G) := by
    dsimp only [A,symmetrized]
    rw [lap_factor G hG,mul_assoc]
  have hk : A*(1+tensor G)=0 := by
    dsimp only [A,symmetrized]
    rw [mul_assoc,lap_kill G hG,mul_zero]
  obtain ⟨hrp,hrm⟩ := relations (G⊗ₖ(1 : Matrix α α ℂ)) (J⊗ₖJ) R T (tensor G) A
    (TensorTools.unit_tensor _ _ huJ huJ) (TensorTools.unit_tensor _ _ huG isUnit_one)
    hfactor hAs hk hp hm
  refine ⟨R,hR,hrs,hrp,hrm,?_⟩
  have hb : (nnz A : ℝ)≤2*nnz G*Fintype.card α := by exact_mod_cast support_bound G J hJ
  simp only [Fintype.card_prod,Nat.cast_mul] at hpr
  nlinarith

end ExactFourier.SymLap

end
end

section
noncomputable section
namespace ExactFourier.SignedBits

theorem D_parity (m : ℕ) : ∀ i j,parity m i=parity m j → D m i j=0 := by
  induction m with
  | zero => simp [D]
  | succ m ih =>
    intro i j hij
    rcases i with i|i <;> rcases j with j|j
    · exact ih i j hij
    · rfl
    · have hn : i≠j := by intro he; subst j; simp [parity] at hij
      simp [D,hn]
    · change -(D m i j)=0
      have he : parity m i=parity m j := by simpa [parity] using hij
      rw [ih i j he,neg_zero]

theorem Gamma_parity (m : ℕ) : ∀ i j,parity (m+1) i=parity (m+1) j → Gamma m i j=0 := by
  intro i j hij
  rcases i with i|i <;> rcases j with j|j
  · exact D_parity m i j hij
  · have hn : i≠j := by intro he; subst j; simp [parity] at hij
    simp [Gamma,hn]
  · have hn : i≠j := by intro he; subst j; simp [parity] at hij
    simp [Gamma,hn]
  · change -(D m i j)=0
    have he : parity m i=parity m j := by simpa [parity] using hij
    rw [D_parity m i j he,neg_zero]

theorem parityEquiv_left (m : ℕ) (i : Bits m) : parity (m+1) (parityEquiv m (.inl i))=false := by
  change parity (m+1) (paritySwitch m (.inl i))=false
  cases he : parity m i <;> simp [paritySwitch,parity,he]

theorem parityEquiv_right (m : ℕ) (i : Bits m) : parity (m+1) (parityEquiv m (.inr i))=true := by
  change parity (m+1) (paritySwitch m (.inr i))=true
  cases he : parity m i <;> simp [paritySwitch,parity,he]

end ExactFourier.SignedBits

end
end

section
noncomputable section
namespace ExactFourier.GraphReflection
open scoped ComplexOrder
variable {α : Type} [Fintype α] [DecidableEq α]



theorem graph_square (B : Matrix α α ℂ) (hB : IsUnit B) : graph B*graph B=1 := by
  have hi := Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det _).mp hB)
  have hj := Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det _).mp hB)
  simp [graph,Matrix.fromBlocks_multiply,hi,hj,← Matrix.fromBlocks_one]

theorem graph_price (p : MatrixPrice) (B : Matrix α α ℂ) (hB : IsUnit B) : p.value (graph B)=2*p.value B := by
  have hG : IsUnit (graph B) := isUnit_iff_exists_inv'.mpr ⟨graph B,graph_square B hB⟩
  have hh := p.monomial (graph B) 1 swap hG MonomialMatrix.one swap_monomial
  rw [one_mul] at hh
  have he : graph B*swap=Matrix.fromBlocks B 0 0 B⁻¹ := by simp [graph,swap,Matrix.fromBlocks_multiply]
  rw [he,p.directSum _ _ hB (Matrix.isUnit_nonsing_inv_iff.mpr hB),p.inverse _ hB] at hh
  linarith

end ExactFourier.GraphReflection

end
end

section
noncomputable section
namespace ExactFourier.SignedBits
open scoped Kronecker

theorem parityTensor_square (m : ℕ) : parityTensor m*parityTensor m=1 := by
  rw [parityTensor,Matrix.submatrix_mul_equiv,SymLap.tensor_square _ (Gamma_square m)]
  simp

theorem parityTensor_diag_left (m : ℕ) : (parityTensor m).toBlocks₁₁=0 := by
  ext i j
  change Gamma m (parityEquiv m (.inl i.1)) (parityEquiv m (.inl j.1))*Gamma m i.2 j.2=0
  rw [Gamma_parity m _ _ (by rw [parityEquiv_left,parityEquiv_left]),zero_mul]

theorem parityTensor_diag_right (m : ℕ) : (parityTensor m).toBlocks₂₂=0 := by
  ext i j
  change Gamma m (parityEquiv m (.inr i.1)) (parityEquiv m (.inr j.1))*Gamma m i.2 j.2=0
  rw [Gamma_parity m _ _ (by rw [parityEquiv_right,parityEquiv_right]),zero_mul]

theorem graphB_unit (m : ℕ) : IsUnit (graphB m) := by
  have h := congrArg Matrix.toBlocks₁₁ (parityTensor_square m)
  rw [← Matrix.fromBlocks_toBlocks (parityTensor m),parityTensor_diag_left,parityTensor_diag_right] at h
  simp only [Matrix.fromBlocks_multiply,zero_mul,mul_zero,zero_add,add_zero,
    Matrix.toBlocks_fromBlocks₁₁] at h
  rw [← Matrix.fromBlocks_one,Matrix.toBlocks_fromBlocks₁₁] at h
  exact isUnit_iff_exists_inv.mpr ⟨(parityTensor m).toBlocks₂₁,h⟩

theorem parityTensor_graph (m : ℕ) : parityTensor m=GraphReflection.graph (graphB m) := by
  have h := congrArg Matrix.toBlocks₂₂ (parityTensor_square m)
  rw [← Matrix.fromBlocks_toBlocks (parityTensor m),parityTensor_diag_left,parityTensor_diag_right] at h
  simp only [Matrix.fromBlocks_multiply,zero_mul,mul_zero,zero_add,add_zero,
    Matrix.toBlocks_fromBlocks₂₂] at h
  rw [← Matrix.fromBlocks_one,Matrix.toBlocks_fromBlocks₂₂] at h
  have hi : (parityTensor m).toBlocks₂₁=(graphB m)⁻¹ := (Matrix.inv_eq_left_inv h).symm
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks (parityTensor m)]
  rw [parityTensor_diag_left,parityTensor_diag_right,hi]
  rfl

theorem graphB_real (m : ℕ) : ∀ i j,star (graphB m i j)=graphB m i j := by
  intro i j
  change star (Gamma m (parityEquiv m (.inl i.1)) (parityEquiv m (.inr j.1))*Gamma m i.2 j.2)=_
  rw [star_mul,Gamma_star,Gamma_star]
  exact mul_comm _ _

end ExactFourier.SignedBits

end
end

end OAI
end

section
-- module Solutions.OAIQW_ExactFourier.GraphBlocks
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
noncomputable section
namespace ExactFourier.SignedBits
open scoped Matrix Kronecker

theorem D_weight (m : ℕ) (i j : Bits m) (h : D m i j≠0) :
    weight m i=weight m j+1 := by
  induction m with
  | zero => exact False.elim (h rfl)
  | succ m ih =>
    rcases i with i|i <;> rcases j with j|j
    · exact ih i j h
    · exact False.elim (h rfl)
    · have hij : i=j := by simpa [D,Matrix.one_apply] using h
      subst j; rfl
    · change weight m i+1=weight m j+1+1
      change -(D m i j)≠0 at h
      rw [ih i j (neg_ne_zero.mp h)]

theorem ViV : Vi*V=1 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Vi,V,Matrix.mul_apply,Fin.sum_univ_two]
theorem Vi_monomial : MonomialMatrix Vi := by
  refine ⟨Equiv.swap 0 1,![-1,1],?_,?_⟩
  · intro j; fin_cases j <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [Vi]
theorem X_monomial : MonomialMatrix X := by
  refine ⟨Equiv.swap 0 1,fun _ => 1,by simp,?_⟩
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [X]

theorem gauge_monomial (m : ℕ) : MonomialMatrix (gauge m) :=
  MonomialMatrix.blockDiagonal _ (fun _ => Vi_monomial.pow _)

theorem blockDiagonal_mul_apply {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (A : β → Matrix α α ℂ) (B : Matrix (α×β) (α×β) ℂ) (a b : α) (i j : β) :
    (Matrix.blockDiagonal A*B) (a,i) (b,j)=∑ c,A i a c*B (c,i) (b,j) := by
  classical
  simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.blockDiagonal_apply]

theorem mul_blockDiagonal_apply {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (A : Matrix (α×β) (α×β) ℂ) (B : β → Matrix α α ℂ) (a b : α) (i j : β) :
    (A*Matrix.blockDiagonal B) (a,i) (b,j)=∑ c,A (a,i) (c,j)*B j c b := by
  classical
  simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.blockDiagonal_apply]

theorem gauge_intertwine (m : ℕ) :
    gauge m*Q m=((1 : Matrix (Fin 2) (Fin 2) ℂ)⊗ₖT m)*gauge m := by
  rw [Q,T,Matrix.kronecker_add,Matrix.one_kronecker_one,mul_add,add_mul,mul_one,one_mul]
  congr 1
  ext ⟨a,i⟩ ⟨b,j⟩
  rw [gauge,blockDiagonal_mul_apply,mul_blockDiagonal_apply]
  simp only [Matrix.kronecker_apply,Matrix.one_apply]
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,← mul_assoc]
  rw [← Finset.sum_mul]
  change (Vi^weight m i*V) a b*D m i j=D m i j*(Vi^weight m j) a b
  by_cases h : D m i j=0
  · simp [h]
  · rw [D_weight m i j h,pow_succ,mul_assoc,ViV,mul_one,mul_comm]

theorem Q_unit (m : ℕ) : IsUnit (Q m) := by
  have hs : (V⊗ₖD m)*(V⊗ₖD m)=0 := by
    rw [← Matrix.mul_kronecker_mul,D_square,Matrix.kronecker_zero]
  rw [Q,isUnit_iff_exists_inv']
  refine ⟨1-V⊗ₖD m,?_⟩
  rw [sub_mul,mul_add,mul_add,one_mul,one_mul,mul_one,hs]
  abel

theorem Q_price (p : MatrixPrice) (m : ℕ) : p.value (Q m)=2*p.value (T m) := by
  have h := p.monomial (Q m) (gauge m) 1 (Q_unit m) (gauge_monomial m) MonomialMatrix.one
  rw [mul_one,gauge_intertwine] at h
  have ht := TensorTools.unit_tensor (1 : Matrix (Fin 2) (Fin 2) ℂ) (T m) isUnit_one (T_unit m)
  rw [← one_mul ((1 : Matrix (Fin 2) (Fin 2) ℂ)⊗ₖT m),
    p.monomial _ 1 (gauge m) ht MonomialMatrix.one (gauge_monomial m),
    p.tensor _ _ isUnit_one (T_unit m),p.one,mul_zero,zero_add] at h
  norm_num at h
  exact h.symm

end ExactFourier.SignedBits

end
end

section
noncomputable section
namespace ExactFourier.SignedBits
open scoped Matrix Kronecker

theorem Gamma_Q (m : ℕ) : Gamma m=Matrix.reindex (twoProdEquiv (Bits m)) (twoProdEquiv (Bits m))
    ((X⊗ₖ(1 : Matrix (Bits m) (Bits m) ℂ))*Q m) := by
  rw [Q,mul_add,mul_one,← Matrix.mul_kronecker_mul,one_mul]
  ext i j; rcases i with i|i <;> rcases j with j|j <;>
    simp [Gamma,Matrix.reindex_apply,twoProdEquiv,X,V
      ]

theorem Gamma_price (p : MatrixPrice) (m : ℕ) :
    p.value (Gamma m)=(m:ℝ)*2^m := by
  have hx := X_monomial.tensor (MonomialMatrix.one (ι := Bits m))
  have hxu := MonomialMatrix.unit _ hx
  rw [Gamma_Q,p.reindex _ _ (hxu.mul (Q_unit m))]
  have hh := p.monomial (Q m) (X⊗ₖ(1 : Matrix (Bits m) (Bits m) ℂ)) 1
    (Q_unit m) hx MonomialMatrix.one
  rw [mul_one] at hh
  rw [hh,Q_price,price]

end ExactFourier.SignedBits

end
end

section
noncomputable section
namespace ExactFourier
open SignedBits
open scoped Kronecker

theorem reflection_inequality (p : MatrixPrice) (m : ℕ) :
    (m:ℝ)*(2^(m+1))^2≤(3:ℝ)/4*(2*((m+2)*2^m)*2^(m+1))+6*(2^(m+1))^2 := by
  let G := Gamma m
  let J₀ := J (m+1) false
  obtain ⟨s,hs,hJs⟩ := J_sign (m+1) false
  obtain ⟨R,hR,hRs,hRp,hRm,hRc⟩ := SymLap.exists_tensor_reflection p G J₀
    (Gamma_square m) (J_monomial (m+1) false) s hs hJs (Gamma_symmetry m)
    (Gamma_star m) (J_star (m+1) false)
  let e := tensorParityEquiv m
  let R' := R.submatrix e e
  have hRu : IsUnit R := isUnit_iff_exists_inv'.mpr ⟨R,hR⟩
  have hR'u : IsUnit R' := (Matrix.isUnit_submatrix_equiv e e).mpr hRu
  have hR's : R'.IsSymm := by
    change (R.submatrix e e).transpose=R.submatrix e e
    rw [Matrix.transpose_submatrix,hRs.eq]
  let φ := (Matrix.reindexAlgEquiv ℂ ℂ e.symm).toAlgHom
  have hφG : φ (SymLap.tensor G)=GraphReflection.graph (graphB m) := parityTensor_graph m
  have hφR : φ R=R' := rfl
  have hφGt : φ (SymLap.tensor G).transpose=(GraphReflection.graph (graphB m)).transpose := by
    rw [← hφG]
    change ((SymLap.tensor G).transpose).submatrix e e=((SymLap.tensor G).submatrix e e).transpose
    exact (Matrix.transpose_submatrix _ e e).symm
  have hp' : GraphReflection.graph (graphB m)*(1+R')=1+R' := by
    simpa only [map_mul,map_add,map_one,hφG,hφR] using congrArg φ hRp
  have hm' : (GraphReflection.graph (graphB m)).transpose*(1-R')=-(1-R') := by
    simpa only [map_mul,map_sub,map_one,map_neg,hφGt,hφR] using congrArg φ hRm
  have heR := Matrix.fromBlocks_toBlocks R'
  have hlow := GraphReflection.lower_bound_blocks p (graphB m) R'.toBlocks₁₁ R'.toBlocks₁₂
    R'.toBlocks₂₁ R'.toBlocks₂₂ (graphB_unit m) (graphB_real m)
    (heR.symm ▸ hR'u) (heR.symm ▸ hR's) (heR.symm ▸ hp') (heR.symm ▸ hm')
  rw [heR] at hlow
  have hpR : p.value R'=p.value R := p.reindex e.symm R hRu
  rw [hpR] at hlow
  have hprice : 2*p.value (graphB m)=(m:ℝ)*(2^(m+1))^2 := by
    rw [← GraphReflection.graph_price p _ (graphB_unit m),← parityTensor_graph]
    have hu := TensorTools.unit_tensor G G (Gamma_unit m) (Gamma_unit m)
    rw [show parityTensor m=Matrix.reindex e.symm e.symm (G⊗ₖG) from rfl,
      p.reindex _ _ hu,p.tensor _ _ (Gamma_unit m) (Gamma_unit m),Gamma_price,bits_card]
    simp only [Nat.cast_pow,Nat.cast_ofNat]
    rw [pow_succ]
    ring
  rw [hprice] at hlow
  have hnnz := Gamma_count m
  change nnz G=(m+2)*2^m at hnnz
  rw [hnnz,bits_card] at hRc
  have hh : Fintype.card (Half m)=2^m*2^(m+1) := by
    rw [Fintype.card_prod,bits_card,bits_card]
  rw [hh] at hlow
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] at hRc hlow
  rw [show (2:ℝ)^(m+1)=2^m*2 from pow_succ _ _] at hRc hlow ⊢
  nlinarith

theorem no_matrixPrice (p : MatrixPrice) : False := by
  have h := reflection_inequality p 32
  norm_num at h

end ExactFourier

end
end

section
noncomputable section
namespace ExactFourier
/-- The missing finite-win theorem, from exact comparison packing and the sparse
reflection contradiction. No global price is taken as an assumption. -/
theorem finite_win_oai : FiniteWinStatement := by
 by_contra hno
 obtain ⟨p⟩ := Packing.rawPrice_exists hno
 exact no_matrixPrice p.toMatrixPrice
end ExactFourier

end
end

end OAI
end

theorem OAI.ExactFourier.finite_win : type_of% @OAI.ExactFourier.finite_win_oai := @OAI.ExactFourier.finite_win_oai

end

section -- d6aa88aa-fdab-46b8-9365-87415e2fb0aa


section
-- module Solutions.OAIQW_ExactFourier.Main
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactFourier

theorem main_theorem_oai : MainStatement := win_to_fourier finite_win

end ExactFourier

end

end OAI
end

theorem OAI.ExactFourier.main_theorem : type_of% @OAI.ExactFourier.main_theorem_oai := @OAI.ExactFourier.main_theorem_oai

end

end

section -- LegacyCircuitTransfer


namespace ExactDFT.LegacyTransfer

abbrev LegacyGate := OAI.ExactFourier.Gate
abbrev LegacyProgram := OAI.ExactFourier.Program
abbrev LegacyCircuit := OAI.ExactFourier.Circuit

def shiftWire {n s : ℕ} : Fin n ⊕ Fin s → Fin n ⊕ Fin (s+1) :=
  Sum.map id Fin.succ

/-- The legacy array appends gates and has a permanent zero wire. The
platform counts newest-first gate registers and has no permanent zero input. -/
def wire (n : ℕ) : (s : ℕ) → Fin (n+1+s) → Option (Fin n ⊕ Fin s)
  | 0 => Fin.lastCases none (fun i => some (.inl i))
  | s+1 => Fin.lastCases (some (.inr 0)) (fun i => (wire n s i).map shiftWire)

def readZero {W : Type} (v : W → ℂ) : Option W → ℂ :=
  fun o => o.elim 0 v

def coeff {W : Type} (c : ℂ) : Option W → ℂ :=
  fun o => o.elim 0 (fun _ => c)

theorem coeff_getD {W : Type} (fallback : W) (v : W → ℂ) (c : ℂ) (o : Option W) :
    coeff c o * v (o.getD fallback) = c * readZero v o := by
  cases o <;> simp [coeff,readZero]

def gate {w : ℕ} {W : Type} (fallback : W) (r : Fin w → Option W) :
    LegacyGate w → BinaryGate ℂ W
  | .add i j => ⟨(r i).getD fallback,(r j).getD fallback,coeff 1 (r i),coeff 1 (r j)⟩
  | .sub i j => ⟨(r i).getD fallback,(r j).getD fallback,coeff 1 (r i),coeff (-1) (r j)⟩
  | .scale c i => ⟨(r i).getD fallback,fallback,coeff c (r i),0⟩

theorem gate_eval {w : ℕ} {W : Type} (fallback : W) (r : Fin w → Option W)
    (g : LegacyGate w) (v : W → ℂ) :
    (gate fallback r g).eval v = g.eval (fun i => readZero v (r i)) := by
  cases g <;> simp [gate,BinaryGate.eval,OAI.ExactFourier.Gate.eval,coeff_getD,sub_eq_add_neg]

def compile {n : ℕ} (fallback : Fin n) : {s : ℕ} → LegacyProgram n s → Program ℂ (Fin n) s
  | _,.nil => .nil
  | _,@OAI.ExactFourier.Program.step _ r p g => .step (compile fallback p) (gate (.inl fallback) (wire n r) g)

theorem lifted_eval {n s : ℕ} (p : Program ℂ (Fin n) s)
    (g : BinaryGate ℂ (Fin n ⊕ Fin s)) (x : Fin n → ℂ) (o : Option (Fin n ⊕ Fin s)) :
    readZero (Sum.elim x ((Program.step p g).value x)) (o.map shiftWire) =
      readZero (Sum.elim x (p.value x)) o := by
  cases o with
  | none => rfl
  | some a =>
    cases a with
    | inl i => rfl
    | inr j => simp [shiftWire,readZero,Program.value]

theorem compile_eval {n s : ℕ} (fallback : Fin n) (p : LegacyProgram n s)
    (x : Fin n → ℂ) (i : Fin (n+1+s)) :
    readZero (Sum.elim x ((compile fallback p).value x)) (wire n s i) = p.eval x i := by
  induction p with
  | nil =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [wire,compile,readZero,OAI.ExactFourier.Program.eval]
    · simp [wire,compile,readZero,OAI.ExactFourier.Program.eval]
  | @step r p g ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have h : (fun i => readZero (Sum.elim x ((compile fallback p).value x)) (wire n r i)) =
          p.eval x := funext ih
      simp only [wire,Fin.lastCases_last,compile,readZero,Option.elim_some,Sum.elim_inr,
        Program.value,Fin.cases_zero,OAI.ExactFourier.Program.eval,Fin.snoc_last]
      rw [gate_eval,h]
    · simpa only [wire,compile,Fin.lastCases_castSucc,OAI.ExactFourier.Program.eval,Fin.snoc_castSucc,
          lifted_eval] using ih j

def compileCircuit {n : ℕ} (fallback : Fin n) (C : LegacyCircuit n) :
    Circuit ℂ (Fin n) (Fin n) C.size where
  program := compile fallback C.program
  output i := match wire n C.size (C.outputs i) with
    | none => .zero
    | some w => .scaled 1 w

theorem compileCircuit_eval {n : ℕ} (fallback : Fin n) (C : LegacyCircuit n)
    (x : Fin n → ℂ) (i : Fin n) :
    (compileCircuit fallback C).eval x i = C.eval x i := by
  have he := compile_eval fallback C.program x (C.outputs i)
  unfold OAI.ExactFourier.Circuit.eval
  cases h : wire n C.size (C.outputs i) with
  | none => simpa [compileCircuit,Circuit.eval,Readout.eval,h,readZero] using he
  | some w => simpa [compileCircuit,Circuit.eval,Readout.eval,h,readZero] using he

theorem compileCircuit_matrix {n : ℕ} (fallback : Fin n) (C : LegacyCircuit n)
    (h : C.Computes (OAI.ExactFourier.fourierMatrix n)) :
    (compileCircuit fallback C).matrix = dftMatrix n := by
  classical
  ext o i
  unfold Circuit.matrix
  rw [compileCircuit_eval,congrFun (h _) o]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, OAI.ExactFourier.fourierMatrix,
    OAI.ExactFourier.zeta,dftMatrix,root]

theorem subsequence_of_legacy (h : OAI.ExactFourier.MainStatement) :
    ∀ c : ℝ, 0 < c → ∀ N₀ : ℕ, 2 ≤ N₀ → ∃ n : ℕ, N₀ ≤ n ∧
      ∃ s : ℕ, ∃ p : Circuit ℂ (Fin n) (Fin n) s,
        p.matrix = dftMatrix n ∧ (s : ℝ) < c * (n : ℝ) * Real.logb 2 (n : ℝ) := by
  intro c hc N₀ hN₀
  obtain ⟨n,hn,C,hC,hS⟩ := h c hc N₀ hN₀
  let fallback : Fin n := ⟨0, by omega⟩
  exact ⟨n,hn,C.size,compileCircuit fallback C,compileCircuit_matrix fallback C hC,hS⟩

#print axioms subsequence_of_legacy

end ExactDFT.LegacyTransfer

end

namespace ExactDFT

theorem _root_.solution :
    ∀ c : ℝ, 0 < c → ∀ N₀ : ℕ, 2 ≤ N₀ → ∃ n : ℕ, N₀ ≤ n ∧
      ∃ s : ℕ, ∃ p : Circuit ℂ (Fin n) (Fin n) s,
        p.matrix = dftMatrix n ∧ (s : ℝ) < c * (n : ℝ) * Real.logb 2 (n : ℝ) := LegacyTransfer.subsequence_of_legacy OAI.ExactFourier.main_theorem

end ExactDFT
