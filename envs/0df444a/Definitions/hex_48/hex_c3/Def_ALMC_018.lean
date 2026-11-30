-- Prove2me | Definitions.hex_48.hex_c3.Def_ALMC_018
-- name    : ALMC_018
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:48:15.13035+00:00
-- url     : https://prove2.me/theorems/48c37bae-6271-5b07-ba9d-7b5385d4e38c
-- title:
--   Almost-linear modular composition library, part 018
-- statement:
--   Part `ALMC_018` of the formal library behind the uniform almost-linear modular-composition circuits (Zhou--Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings, Theorem 1.1): the authors' division-free arithmetic and almost-linear modular-composition Lean developments (ported to this Mathlib), flat platform circuits, postfix circuit programs and their polynomial-time generation, and computable mirrors of the circuit builders. It contains the modules `Solutions.DF.LinearCircuit.Basic`, `Solutions.DF.LinearCircuit.Rename`, `Solutions.DF.LinearCircuit.Compile`, `Solutions.DF.LinearStraightLine.MultiplicationCount` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ALMC_010`.
-- source:
--   Y. Zhou and M. Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings (Theorem 1.1); authors' Lean repositories almost-linear-modular-composition-lean and division-free-arithmetic-lean (Apache-2.0); modules listed in the description

import Definitions.hex_8c.hex_48.Def_ALMC_010

section
namespace DivisionFree
open scoped BigOperators
inductive LinearCircuit (K : Type) : Type → Type → Type 1 where
  | wire {I O : Type} (select : O → I) : LinearCircuit K I O
  | zero {I O : Type} : LinearCircuit K I O
  | add : LinearCircuit K Bool PUnit
  | neg : LinearCircuit K PUnit PUnit
  | scale (c : K) : LinearCircuit K PUnit PUnit
  | comp {I J O : Type} [Fintype J]
      (first : LinearCircuit K I J) (second : LinearCircuit K J O) :
      LinearCircuit K I O
  | pair {I O P : Type} (left : LinearCircuit K I O)
      (right : LinearCircuit K I P) : LinearCircuit K I (O ⊕ P)
  | bundle {I J O : Type} [Fintype J]
      (branches : J → LinearCircuit K I O) : LinearCircuit K I (J × O)
namespace LinearCircuit
variable {K I O : Type}
noncomputable def eval {R : Type*} [Ring R] :
    {I O : Type} → LinearCircuit K I O → (K → R) → (I → R) → O → R
  | _, _, .wire select, params, input => fun o => input (select o)
  | _, _, .zero, _, _ => fun _ => 0
  | _, _, .add, _, input => fun _ => input false + input true
  | _, _, .neg, _, input => fun _ => -input PUnit.unit
  | _, _, .scale c, params, input => fun _ => params c * input PUnit.unit
  | _, _, @LinearCircuit.comp _ _ J _ inst first second, params, input => by
      letI := inst
      exact second.eval params (first.eval params input)
  | _, _, .pair left right, params, input =>
      Sum.elim (left.eval params input) (right.eval params input)
  | _, _, @LinearCircuit.bundle _ _ J _ inst branches, params, input => by
      letI := inst
      exact fun p => (branches p.1).eval params input p.2
@[simp] theorem eval_wire {R : Type*} [Ring R]
    (select : O → I) (params : K → R) (input : I → R) (o : O) :
    (wire (K := K) select).eval params input o = input (select o) := rfl
@[simp] theorem eval_zero {R : Type*} [Ring R]
    (params : K → R) (input : I → R) (o : O) :
    (zero : LinearCircuit K I O).eval params input o = 0 := rfl
@[simp] theorem eval_add {R : Type*} [Ring R]
    (params : K → R) (input : Bool → R) (o : PUnit) :
    add.eval params input o = input false + input true := rfl
@[simp] theorem eval_neg {R : Type*} [Ring R]
    (params : K → R) (input : PUnit → R) (o : PUnit) :
    neg.eval params input o = -input PUnit.unit := rfl
@[simp] theorem eval_scale {R : Type*} [Ring R]
    (c : K) (params : K → R) (input : PUnit → R) (o : PUnit) :
    (scale c).eval params input o = params c * input PUnit.unit := rfl
@[simp] theorem eval_comp {R : Type*} [Ring R] {J : Type} [Fintype J]
    (first : LinearCircuit K I J) (second : LinearCircuit K J O)
    (params : K → R) (input : I → R) (o : O) :
    (comp first second).eval params input o =
      second.eval params (first.eval params input) o := rfl
@[simp] theorem eval_pair_inl {R : Type*} [Ring R] {P : Type}
    (left : LinearCircuit K I O) (right : LinearCircuit K I P)
    (params : K → R) (input : I → R) (o : O) :
    (pair left right).eval params input (Sum.inl o) = left.eval params input o := rfl
@[simp] theorem eval_pair_inr {R : Type*} [Ring R] {P : Type}
    (left : LinearCircuit K I O) (right : LinearCircuit K I P)
    (params : K → R) (input : I → R) (o : P) :
    (pair left right).eval params input (Sum.inr o) = right.eval params input o := rfl
@[simp] theorem eval_bundle {R : Type*} [Ring R] {J : Type} [Fintype J]
    (branches : J → LinearCircuit K I O) (params : K → R)
    (input : I → R) (o : J × O) :
    (bundle branches).eval params input o = (branches o.1).eval params input o.2 := rfl
def cost : {I O : Type} → LinearCircuit K I O → ℕ
  | _, _, .wire _ => 0
  | _, _, .zero => 0
  | _, _, .add => 1
  | _, _, .neg => 1
  | _, _, .scale _ => 1
  | _, _, @LinearCircuit.comp _ _ _ _ _ first second => cost first + cost second
  | _, _, .pair left right => cost left + cost right
  | _, _, @LinearCircuit.bundle _ _ J _ _ branches => ∑ j : J, cost (branches j)
def multiplications : {I O : Type} → LinearCircuit K I O → ℕ
  | _, _, .wire _ => 0
  | _, _, .zero => 0
  | _, _, .add => 0
  | _, _, .neg => 0
  | _, _, .scale _ => 1
  | _, _, @LinearCircuit.comp _ _ _ _ _ first second => multiplications first + multiplications second
  | _, _, .pair left right => multiplications left + multiplications right
  | _, _, @LinearCircuit.bundle _ _ J _ _ branches => ∑ j : J, multiplications (branches j)
def compile [Fintype K] : {I O : Type} → LinearCircuit K I O → Circuit (K ⊕ I) O
  | _, _, .wire select => .wire (fun o => Sum.inr (select o))
  | _, _, .zero => .zero
  | _, _, .add => .comp (.wire Sum.inr) .add
  | _, _, .neg => .comp (.wire (fun _ : PUnit => Sum.inr PUnit.unit)) .neg
  | _, _, .scale c => .comp
      (.wire (fun b : Bool => if b then Sum.inr PUnit.unit else Sum.inl c)) .mul
  | _, _, @LinearCircuit.comp _ _ J _ inst first second => by
      letI := inst
      exact .comp (.pair (.wire Sum.inl) (first.compile)) second.compile
  | _, _, .pair left right => .pair left.compile right.compile
  | _, _, @LinearCircuit.bundle _ _ J _ inst branches => by
      letI := inst
      exact .bundle (fun j => (branches j).compile)
theorem compile_eval [Fintype K] {R : Type*} [Ring R]
    (C : LinearCircuit K I O) {params : K → R} {input : I → R} :
    C.compile.eval (Sum.elim params input) = C.eval params input := by
  induction C generalizing params with
  | wire select => rfl
  | zero => rfl
  | add => funext o; simp [compile, eval]
  | neg => funext o; simp [compile, eval]
  | scale c =>
      funext o
      simp [compile, eval]
  | comp first second ihFirst ihSecond =>
      funext o
      simp only [compile, Circuit.eval_comp]
      have hpair : ((Circuit.wire Sum.inl).pair first.compile).eval
          (Sum.elim params input) =
          Sum.elim params (first.compile.eval (Sum.elim params input)) := by
        funext z
        cases z with
        | inl k => simp
        | inr j => rfl
      rw [hpair, ihFirst (params := params) (input := input)]
      rw [eval_comp]
      exact congrFun (ihSecond (params := params)
        (input := first.eval params input)) o
  | pair left right ihLeft ihRight =>
      funext o
      cases o with
      | inl o =>
          simp only [compile, Circuit.eval_pair_inl, eval_pair_inl]
          exact congrFun (ihLeft (params := params) (input := input)) o
      | inr o =>
          simp only [compile, Circuit.eval_pair_inr, eval_pair_inr]
          exact congrFun (ihRight (params := params) (input := input)) o
  | bundle branches ih =>
      funext o
      simp [compile, Circuit.eval_bundle, ih]
theorem compile_cost [Fintype K] {I O : Type}
    (C : LinearCircuit K I O) : C.compile.cost = C.cost := by
  induction C with
  | wire select => rfl
  | zero => rfl
  | add => simp [compile, cost]
  | neg => simp [compile, cost]
  | scale c => simp [compile, cost]
  | comp first second ihFirst ihSecond =>
      simp [compile, cost, ihFirst, ihSecond]
  | pair left right ihLeft ihRight => simp [compile, cost, ihLeft, ihRight]
  | bundle branches ih => simp [compile, cost, ih]
theorem compile_multiplications [Fintype K] {I O : Type}
    (C : LinearCircuit K I O) : C.compile.multiplications = C.multiplications := by
  induction C with
  | wire select => rfl
  | zero => rfl
  | add => simp [compile, multiplications]
  | neg => simp [compile, multiplications]
  | scale c => simp [compile, multiplications]
  | comp first second ihFirst ihSecond =>
      simp [compile, multiplications, ihFirst, ihSecond]
  | pair left right ihLeft ihRight => simp [compile, multiplications, ihLeft, ihRight]
  | bundle branches ih => simp [compile, multiplications, ih]
end LinearCircuit
end DivisionFree
end
section
namespace DivisionFree.LinearCircuit
open scoped BigOperators
variable {K L I O : Type}
def mapParams (f : K → L) : {I O : Type} → LinearCircuit K I O → LinearCircuit L I O
  | _, _, .wire select => .wire select
  | _, _, .zero => .zero
  | _, _, .add => .add
  | _, _, .neg => .neg
  | _, _, .scale c => .scale (f c)
  | _, _, @LinearCircuit.comp _ _ J _ inst first second => by
      letI := inst
      exact .comp (mapParams f first) (mapParams f second)
  | _, _, .pair left right => .pair (mapParams f left) (mapParams f right)
  | _, _, @LinearCircuit.bundle _ _ J _ inst branches => by
      letI := inst
      exact .bundle (fun j => mapParams f (branches j))
theorem cost_mapParams (f : K → L) (C : LinearCircuit K I O) :
    (mapParams f C).cost = C.cost := by
  induction C with
  | wire select => rfl
  | zero => rfl
  | add => rfl
  | neg => rfl
  | scale c => rfl
  | comp first second ihFirst ihSecond => simp [mapParams, cost, ihFirst, ihSecond]
  | pair left right ihLeft ihRight => simp [mapParams, cost, ihLeft, ihRight]
  | bundle branches ih => simp [mapParams, cost, ih]
theorem multiplications_mapParams (f : K → L) (C : LinearCircuit K I O) :
    (mapParams f C).multiplications = C.multiplications := by
  induction C with
  | wire select => rfl
  | zero => rfl
  | add => rfl
  | neg => rfl
  | scale c => rfl
  | comp first second ihFirst ihSecond => simp [mapParams, multiplications, ihFirst, ihSecond]
  | pair left right ihLeft ihRight => simp [mapParams, multiplications, ihLeft, ihRight]
  | bundle branches ih => simp [mapParams, multiplications, ih]
theorem eval_mapParams {R : Type*} [Ring R] (f : K → L)
    (C : LinearCircuit K I O) (params : L → R) (input : I → R) :
    (mapParams f C).eval params input = C.eval (params ∘ f) input := by
  induction C generalizing params with
  | wire select => rfl
  | zero => rfl
  | add => rfl
  | neg => rfl
  | scale c => rfl
  | comp first second ihFirst ihSecond =>
      funext o
      simp only [mapParams, eval_comp]
      rw [ihFirst, ihSecond]
  | pair left right ihLeft ihRight =>
      funext o
      cases o with
      | inl o => exact congrFun (ihLeft params input) o
      | inr o => exact congrFun (ihRight params input) o
  | bundle branches ih =>
      funext o
      exact congrFun (ih o.1 params input) o.2
theorem eval_zero_inputs {R : Type*} [CommRing R]
    (C : LinearCircuit K I O) (params : K → R) :
    C.eval params (fun _ => 0) = fun _ => 0 := by
  induction C with
  | wire select => rfl
  | zero => rfl
  | add => simp [eval]
  | neg => simp [eval]
  | scale c => simp [eval]
  | comp first second ihFirst ihSecond =>
      funext o
      rw [eval_comp, ihFirst, ihSecond]
  | pair left right ihLeft ihRight =>
      funext o
      cases o with
      | inl o => exact congrFun ihLeft o
      | inr o => exact congrFun ihRight o
  | bundle branches ih =>
      funext o
      exact congrFun (ih o.1) o.2
theorem eval_add_inputs {R : Type*} [CommRing R]
    (C : LinearCircuit K I O) (params : K → R) (x y : I → R) :
    C.eval params (fun i => x i + y i) =
      fun o => C.eval params x o + C.eval params y o := by
  induction C with
  | wire select => rfl
  | zero => simp [eval]
  | add =>
      funext o
      simp [eval]
      ring
  | neg =>
      funext o
      simp [eval]
      ring
  | scale c =>
      funext o
      simp [eval, mul_add]
  | comp first second ihFirst ihSecond =>
      funext o
      rw [eval_comp, ihFirst x y]
      rw [eval_comp, ihSecond (first.eval params x) (first.eval params y)]
      rw [eval_comp]
  | pair left right ihLeft ihRight =>
      funext o
      cases o with
      | inl o => exact congrFun (ihLeft x y) o
      | inr o => exact congrFun (ihRight x y) o
  | bundle branches ih =>
      funext o
      exact congrFun (ih o.1 x y) o.2
theorem eval_smul_inputs {R : Type*} [CommRing R]
    (C : LinearCircuit K I O) (params : K → R) (a : R) (x : I → R) :
    C.eval params (fun i => a * x i) =
      fun o => a * C.eval params x o := by
  induction C generalizing a with
  | wire select => rfl
  | zero => simp [eval]
  | add =>
      funext o
      simp [eval, mul_add]
  | neg =>
      funext o
      simp [eval]
  | scale c =>
      funext o
      simp [eval]
      ring
  | comp first second ihFirst ihSecond =>
      funext o
      rw [eval_comp, ihFirst a x]
      rw [eval_comp, ihSecond a (first.eval params x)]
  | pair left right ihLeft ihRight =>
      funext o
      cases o with
      | inl o => exact congrFun (ihLeft a x) o
      | inr o => exact congrFun (ihRight a x) o
  | bundle branches ih =>
      funext o
      exact congrFun (ih o.1 a x) o.2
end DivisionFree.LinearCircuit
end
section
namespace DivisionFree.LinearCircuit
open LinearStraightLine
open Matrix
open scoped BigOperators
universe u
variable {k : ℕ} {I O J : Type}
structure Lowered (C : LinearCircuit (Fin k) I O)
    (n : ℕ) (zero : Fin n) (inputs : I → Fin n) where
  registers : ℕ
  code : Prefix k n registers
  outputs : O → Fin registers
  cost_eq : code.cost = C.cost
  multiplications_eq : code.multiplications = C.multiplications
  correct : ∀ (R : Type u) [CommRing R] (p : Fin k → R) (x : Fin n → R),
    x zero = 0 → ∀ o,
      code.eval p x (outputs o) = C.eval p (fun i => x (inputs i)) o
private structure BundleLowered (C : J → LinearCircuit (Fin k) I O)
    (js : List J) (n : ℕ) (zero : Fin n) (inputs : I → Fin n) where
  registers : ℕ
  code : Prefix k n registers
  outputs : J × O → Fin registers
  cost_eq : code.cost = (js.map fun j => (C j).cost).sum
  multiplications_eq : code.multiplications =
    (js.map fun j => (C j).multiplications).sum
  correct : ∀ (R : Type u) [CommRing R] (p : Fin k → R) (x : Fin n → R),
    x zero = 0 → ∀ j o, j ∈ js →
      code.eval p x (outputs (j, o)) = (C j).eval p (fun i => x (inputs i)) o
private noncomputable def lowerBundle [DecidableEq J]
    (C : J → LinearCircuit (Fin k) I O)
    (lower : ∀ j n zero inputs, Lowered.{u} (C j) n zero inputs) :
    ∀ (js : List J) (n : ℕ) (zero : Fin n) (inputs : I → Fin n),
      BundleLowered.{u} C js n zero inputs
  | [], n, zreg, _ =>
      { registers := n
        code := .nil
        outputs := fun _ => zreg
        cost_eq := rfl
        multiplications_eq := rfl
        correct := by simp }
  | j :: js, n, zreg, inputs => by
      let A := lower j n zreg inputs
      let B := lowerBundle C lower js A.registers (Fin.castLE A.code.le zreg)
        (fun i => Fin.castLE A.code.le (inputs i))
      refine
        { registers := B.registers
          code := A.code.append B.code
          outputs := fun jo => if jo.1 = j then Fin.castLE B.code.le (A.outputs jo.2)
            else B.outputs jo
          cost_eq := ?_
          multiplications_eq := ?_
          correct := ?_ }
      · rw [Prefix.append_cost, A.cost_eq, B.cost_eq]
        rfl
      · rw [Prefix.append_multiplications, A.multiplications_eq, B.multiplications_eq]
        rfl
      · intro R _ p x hx l o hl
        rw [Prefix.append_eval]
        by_cases hlj : l = j
        · subst l
          simp only [↓reduceIte]
          rw [Prefix.eval_old]
          exact A.correct R p x hx o
        · simp only [hlj, ↓reduceIte]
          have hx' : A.code.eval p x (Fin.castLE A.code.le zreg) = 0 := by
            rw [Prefix.eval_old, hx]
          have h := B.correct R p (A.code.eval p x) hx' l o (by simpa [hlj] using hl)
          have hinput : (fun i => A.code.eval p x (Fin.castLE A.code.le (inputs i))) =
              (fun i => x (inputs i)) := funext fun i => Prefix.eval_old A.code p x (inputs i)
          simpa only [hinput] using h
noncomputable def lower (C : LinearCircuit (Fin k) I O) :
    ∀ (n : ℕ) (zero : Fin n) (inputs : I → Fin n), Lowered.{u} C n zero inputs := by
  classical
  induction C with
  | wire select =>
      intro n zero inputs
      exact ⟨n, .nil, fun o => inputs (select o), rfl, rfl, by intros; rfl⟩
  | zero =>
      intro n zero inputs
      exact ⟨n, .nil, fun _ => zero, rfl, rfl, by intro R _ p x hx o; exact hx⟩
  | add =>
      intro n zero inputs
      refine ⟨n + 1, .step (.add (inputs false) (inputs true)) .nil,
        fun _ => Fin.last n, rfl, ?_, ?_⟩
      · simp [Prefix.multiplications, Gate.circuit, Circuit.multiplications,
          LinearCircuit.multiplications]
      ·
        intro R _ p x hx o
        simp [Prefix.eval, Gate.eval, eval]
  | neg =>
      intro n zero inputs
      refine ⟨n + 1, .step (.neg (inputs PUnit.unit)) .nil,
        fun _ => Fin.last n, rfl, ?_, ?_⟩
      · simp [Prefix.multiplications, Gate.circuit, Circuit.multiplications,
          LinearCircuit.multiplications]
      · intro R _ p x hx o
        simp [Prefix.eval, Gate.eval, eval]
  | scale c =>
      intro n zero inputs
      refine ⟨n + 1, .step (.scale c (inputs PUnit.unit)) .nil,
        fun _ => Fin.last n, rfl, ?_, ?_⟩
      · simp [Prefix.multiplications, Gate.circuit, Circuit.multiplications,
          LinearCircuit.multiplications]
      · intro R _ p x hx o
        simp [Prefix.eval, Gate.eval, eval]
  | comp first second ihFirst ihSecond =>
      intro n zero inputs
      let A := ihFirst n zero inputs
      let B := ihSecond A.registers (Fin.castLE A.code.le zero) A.outputs
      refine ⟨B.registers, A.code.append B.code, B.outputs, ?_, ?_, ?_⟩
      · simp only [Prefix.append_cost, A.cost_eq, B.cost_eq, cost]
      · simp only [Prefix.append_multiplications, A.multiplications_eq,
          B.multiplications_eq, multiplications]
      · intro R _ p x hx o
        rw [Prefix.append_eval]
        have hx' : A.code.eval p x (Fin.castLE A.code.le zero) = 0 := by
          rw [Prefix.eval_old, hx]
        have h := B.correct R p (A.code.eval p x) hx' o
        have hinput := funext (A.correct R p x hx)
        simpa only [hinput, eval_comp] using h
  | pair left right ihLeft ihRight =>
      intro n zero inputs
      let A := ihLeft n zero inputs
      let B := ihRight A.registers (Fin.castLE A.code.le zero)
        (fun i => Fin.castLE A.code.le (inputs i))
      refine ⟨B.registers, A.code.append B.code,
        Sum.elim (fun o => Fin.castLE B.code.le (A.outputs o)) B.outputs, ?_, ?_, ?_⟩
      · simp only [Prefix.append_cost, A.cost_eq, B.cost_eq, cost]
      · simp only [Prefix.append_multiplications, A.multiplications_eq,
          B.multiplications_eq, multiplications]
      · intro R _ p x hx o
        rw [Prefix.append_eval]
        cases o with
        | inl o =>
            simp only [Sum.elim_inl, Prefix.eval_old, eval_pair_inl]
            exact A.correct R p x hx o
        | inr o =>
            simp only [Sum.elim_inr, eval_pair_inr]
            have hx' : A.code.eval p x (Fin.castLE A.code.le zero) = 0 := by
              rw [Prefix.eval_old, hx]
            have h := B.correct R p (A.code.eval p x) hx' o
            have hinput : (fun i => A.code.eval p x (Fin.castLE A.code.le (inputs i))) =
                (fun i => x (inputs i)) := funext fun i => Prefix.eval_old A.code p x (inputs i)
            simpa only [hinput] using h
  | bundle branches ih =>
      intro n zero inputs
      let B := lowerBundle branches ih Finset.univ.toList n zero inputs
      refine ⟨B.registers, B.code, B.outputs, ?_, ?_, ?_⟩
      · rw [B.cost_eq]
        simp [cost]
      · rw [B.multiplications_eq]
        simp [multiplications]
      · intro R _ p x hx jo
        exact B.correct R p x hx jo.1 jo.2 (by simp)
noncomputable def toProgram {n m : ℕ} (C : LinearCircuit (Fin k) (Fin n) (Fin m)) :
    Program k n m :=
  let P := lower.{u} C (n + 1) (Fin.last n) Fin.castSucc
  .letGate .zero (P.code.finish fun j => some (P.outputs j))
theorem toProgram_cost {n m : ℕ} (C : LinearCircuit (Fin k) (Fin n) (Fin m)) :
    (toProgram.{u} C).cost = C.cost := by
  simp only [toProgram, Program.cost, Gate.cost, Prefix.finish_cost, Nat.zero_add]
  exact (lower C (n + 1) (Fin.last n) Fin.castSucc).cost_eq
theorem toProgram_compile_multiplications {n m : ℕ}
    (C : LinearCircuit (Fin k) (Fin n) (Fin m)) :
    (toProgram.{u} C).compile.multiplications = C.multiplications := by
  simp only [toProgram, Program.compile, Circuit.comp_multiplications,
    Gate.extend, Gate.circuit, Circuit.pair_multiplications,
    Circuit.wire_multiplications, Circuit.zero_multiplications,
    Nat.zero_add, Prefix.finish_multiplications]
  exact (lower.{u} C (n + 1) (Fin.last n) Fin.castSucc).multiplications_eq
theorem toProgram_eval {n m : ℕ} (C : LinearCircuit (Fin k) (Fin n) (Fin m))
    {R : Type u} [CommRing R] (p : Fin k → R) (x : Fin n → R) :
    (toProgram.{u} C).eval p x = C.eval p x := by
  let P := lower.{u} C (n + 1) (Fin.last n) Fin.castSucc
  have hx : (Fin.snoc x 0 : Fin (n + 1) → R) (Fin.last n) = 0 := by simp
  have h := P.correct R p (Fin.snoc x 0) hx
  funext j
  change (P.code.finish (fun o => some (P.outputs o))).eval p (Fin.snoc x 0) j = _
  rw [Prefix.finish_eval]
  simpa only [outputValue, Option.elim_some, Fin.snoc_castSucc] using h j
theorem transpose_cost {n m : ℕ} (C : LinearCircuit (Fin k) (Fin n) (Fin m)) :
    (toProgram.{u} C).transposeCircuit.cost ≤ 2 * C.cost + m := by
  simpa only [toProgram_cost] using (toProgram.{u} C).transposeCircuit_cost
theorem transpose_adjoint {n m : ℕ} (C : LinearCircuit (Fin k) (Fin n) (Fin m))
    {R : Type u} [CommRing R] (p : Fin k → R) (x : Fin n → R) (y : Fin m → R) :
    (C.eval p x) ⬝ᵥ y =
      x ⬝ᵥ ((toProgram.{u} C).transposeCircuit.eval (Sum.elim p y)) := by
  rw [← toProgram_eval C p x]
  exact (toProgram.{u} C).transposeCircuit_adjoint p x y
end DivisionFree.LinearCircuit
end
section
namespace DivisionFree.LinearStraightLine
open LinearCircuit
variable {n m k : ℕ}
private def scaleCount {n k : ℕ} : LinearProgram.Program n k → ℕ
  | [] => 0
  | .scale _ _ :: gs => scaleCount gs + 1
  | _ :: gs => scaleCount gs
private theorem instruction_compile_multiplications {n k : ℕ}
    (g : LinearProgram.Instruction n k) :
    g.compile.multiplications = match g with
      | .scale _ _ => 1
      | _ => 0 := by
  cases g <;> simp [LinearProgram.Instruction.compile,
    LinearProgram.Instruction.operation, Circuit.multiplications]
private theorem linearProgram_compile_multiplications {n k : ℕ}
    (P : LinearProgram.Program n k) :
    (LinearProgram.compile P).multiplications = scaleCount P := by
  induction P with
  | nil => rfl
  | cons g gs ih =>
      cases g <;> simp [LinearProgram.compile, Circuit.comp_multiplications,
        instruction_compile_multiplications, scaleCount, ih]
      all_goals omega
private theorem scaleCount_append {n k : ℕ} (P Q : LinearProgram.Program n k) :
    scaleCount (P ++ Q) = scaleCount P + scaleCount Q := by
  induction P with
  | nil => simp [scaleCount]
  | cons g gs ih =>
      cases g <;> simp [scaleCount, ih]
      all_goals omega
private theorem scaleCount_mapTranspose {n k : ℕ} (P : LinearProgram.Program n k) :
    scaleCount (P.map LinearProgram.Instruction.transpose) = scaleCount P := by
  induction P with
  | nil => rfl
  | cons g gs ih => cases g <;> simp [scaleCount, LinearProgram.Instruction.transpose, ih]
private theorem scaleCount_reverse {n k : ℕ} (P : LinearProgram.Program n k) :
    scaleCount P.reverse = scaleCount P := by
  induction P with
  | nil => rfl
  | cons g gs ih => cases g <;> simp [scaleCount, scaleCount_append, ih]
private theorem scaleCount_transpose {n k : ℕ} (P : LinearProgram.Program n k) :
    scaleCount (LinearProgram.transpose P) = scaleCount P := by
  induction P with
  | nil => rfl
  | cons g gs ih =>
      rw [LinearProgram.transpose, scaleCount_mapTranspose, scaleCount_reverse]
private theorem gate_pullback_multiplications {n k : ℕ} (g : Gate n k) :
    g.pullbackCircuit.multiplications = g.circuit.multiplications := by
  simp only [Gate.pullbackCircuit, Circuit.comp_multiplications,
    Circuit.wire_multiplications, linearProgram_compile_multiplications]
  cases g <;> simp [Gate.reverseProgram, scaleCount_transpose,
    scaleCount, Gate.initialProgram, Gate.circuit,
    Circuit.multiplications]
private theorem sumList_wire_multiplications {J I : Type} (js : List J)
    (select : J → I) :
    (Circuit.sumList (js.map fun j => Circuit.wire (fun _ : PUnit => select j))).multiplications = 0 := by
  induction js with
  | nil => simp [Circuit.sumList]
  | cons j js ih => simp [Circuit.sumList, ih]
private theorem fiberCircuit_multiplications {n m k : ℕ}
    (w : Fin m → Option (Fin n)) (i : Fin n) :
    (fiberCircuit (k := k) w i).multiplications = 0 := by
  classical
  simpa [fiberCircuit] using
    (sumList_wire_multiplications
      ((Finset.univ.filter (fun j => w j = some i)).toList)
      (fun j => (Sum.inr j : Fin k ⊕ Fin m)))
private theorem sumList_wire_constantBits {J I : Type} (js : List J)
    (select : J → I) :
    (Circuit.sumList (js.map fun j => Circuit.wire (fun _ : PUnit => select j))).constantBits = 0 := by
  induction js with
  | nil => simp [Circuit.sumList, Circuit.constantBits]
  | cons j js ih =>
      simp [Circuit.sumList, Circuit.sum, Circuit.constantBits, ih]
private theorem fiberCircuit_constantBits {n m k : ℕ}
    (w : Fin m → Option (Fin n)) (i : Fin n) :
    (fiberCircuit (k := k) w i).constantBits = 0 := by
  classical
  simpa [fiberCircuit] using
    (sumList_wire_constantBits
      ((Finset.univ.filter (fun j => w j = some i)).toList)
      (fun j => (Sum.inr j : Fin k ⊕ Fin m)))
private theorem instruction_compile_constantBits {n k : ℕ}
    (g : LinearProgram.Instruction n k) : g.compile.constantBits = 0 := by
  cases g <;> simp [LinearProgram.Instruction.compile,
    LinearProgram.Instruction.operation, Circuit.constantBits]
private theorem linearProgram_compile_constantBits {n k : ℕ}
    (P : LinearProgram.Program n k) : (LinearProgram.compile P).constantBits = 0 := by
  induction P with
  | nil => simp [LinearProgram.compile, Circuit.constantBits]
  | cons g gs ih =>
      simp [LinearProgram.compile, Circuit.comp_constantBits,
        instruction_compile_constantBits, ih]
private theorem gate_pullback_constantBits {n k : ℕ} (g : Gate n k) :
    g.pullbackCircuit.constantBits = 0 := by
  simp [Gate.pullbackCircuit, linearProgram_compile_constantBits, Circuit.constantBits]
@[simp] theorem outputTranspose_multiplications {n m k : ℕ}
    (w : Fin m → Option (Fin n)) :
    (outputTranspose (k := k) w).multiplications = 0 := by
  classical
  simp [outputTranspose, fiberCircuit_multiplications, Circuit.multiplications]
theorem Program.transposeCircuit_multiplications (P : Program k n m) :
    P.transposeCircuit.multiplications = P.compile.multiplications := by
  induction P with
  | output w =>
      simp [Program.transposeCircuit, Program.compile, outputTranspose_multiplications,
        outputCircuit, Circuit.multiplications]
  | letGate g body ih =>
      cases g <;> simp [Program.transposeCircuit, Program.compile,
        Circuit.comp_multiplications, Gate.extend,
        Gate.circuit, gate_pullback_multiplications, ih, Circuit.multiplications]
      all_goals omega
theorem Program.compile_constantBits (P : Program k n m) :
    P.compile.constantBits = 0 := by
  induction P with
  | output w => simp [Program.compile, outputCircuit, Circuit.constantBits]
  | letGate g body ih =>
      cases g <;> simp [Program.compile, Gate.extend, Gate.circuit, Circuit.constantBits,
        Circuit.sum, Circuit.negative, ih]
theorem Program.transposeCircuit_constantBits (P : Program k n m) :
    P.transposeCircuit.constantBits = 0 := by
  induction P with
  | output w =>
      simp [Program.transposeCircuit, outputTranspose, fiberCircuit_constantBits,
        Circuit.constantBits]
  | letGate g body ih =>
      cases g <;> simp [Program.transposeCircuit, gate_pullback_constantBits,
        Circuit.comp_constantBits, Circuit.constantBits, ih]
end DivisionFree.LinearStraightLine
end


