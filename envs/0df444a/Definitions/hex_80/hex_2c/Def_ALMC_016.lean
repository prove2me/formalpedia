-- Prove2me | Definitions.hex_80.hex_2c.Def_ALMC_016
-- name    : ALMC_016
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:14:31.155515+00:00
-- url     : https://prove2.me/theorems/802c0785-b91a-412e-bd03-7075f1f2088d
-- title:
--   Almost-linear modular composition library, part 016
-- statement:
--   Part `ALMC_016` of the formal library behind the uniform almost-linear modular-composition circuits (Zhou--Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings, Theorem 1.1): the authors' division-free arithmetic and almost-linear modular-composition Lean developments (ported to this Mathlib), flat platform circuits, postfix circuit programs and their polynomial-time generation, and computable mirrors of the circuit builders. It contains the modules `Solutions.DF.Circuit.Tape`, `Solutions.DF.Circuit.Prepare`, `Solutions.DF.Circuit.Differential`, `Solutions.DF.Circuit.Linearization` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ALMC_015`, `Definitions.Def_ALMC_017`, `Definitions.Def_ALMC_018`.
-- source:
--   Y. Zhou and M. Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings (Theorem 1.1); authors' Lean repositories almost-linear-modular-composition-lean and division-free-arithmetic-lean (Apache-2.0); modules listed in the description

import Definitions.hex_6f.hex_18.Def_ALMC_015
import Definitions.hex_c1.hex_72.Def_ALMC_017
import Definitions.hex_48.hex_c3.Def_ALMC_018

section
namespace DivisionFree.Circuit
open scoped BigOperators
def Tape : {I O : Type} → Circuit I O → Type
  | _, _, .wire _ => Empty
  | _, _, .zero => Empty
  | _, _, .integer _ => Empty
  | _, _, .add => Empty
  | _, _, .neg => Empty
  | _, _, .mul => Bool
  | _, _, @Circuit.comp _ _ _ _ first second => Sum (Tape first) (Tape second)
  | _, _, .pair left right => Sum (Tape left) (Tape right)
  | _, _, @Circuit.bundle _ _ _ _ branches => Sigma fun j => Tape (branches j)
noncomputable instance instFintypeTape {I O : Type} (C : Circuit I O) :
    Fintype (Tape C) := by
  classical
  induction C with
  | wire _ => change Fintype Empty; infer_instance
  | zero => change Fintype Empty; infer_instance
  | integer _ => change Fintype Empty; infer_instance
  | add => change Fintype Empty; infer_instance
  | neg => change Fintype Empty; infer_instance
  | mul => change Fintype Bool; infer_instance
  | comp first second ihFirst ihSecond =>
      change Fintype (Sum (Tape first) (Tape second))
      letI := ihFirst
      letI := ihSecond
      infer_instance
  | pair left right ihLeft ihRight =>
      change Fintype (Sum (Tape left) (Tape right))
      letI := ihLeft
      letI := ihRight
      infer_instance
  | bundle branches ih =>
      letI : ∀ j, Fintype (Tape (branches j)) := ih
      change Fintype (Sigma fun j => Tape (branches j))
      infer_instance
theorem tape_card {I O : Type} (C : Circuit I O) :
    Fintype.card (Tape C) = 2 * C.multiplications := by
  classical
  induction C with
  | wire _ => simp only [Tape, Circuit.multiplications]; exact Fintype.card_eq_zero
  | zero => simp only [Tape, Circuit.multiplications]; exact Fintype.card_eq_zero
  | integer _ => simp only [Tape, Circuit.multiplications]; exact Fintype.card_eq_zero
  | add => simp only [Tape, Circuit.multiplications]; exact Fintype.card_eq_zero
  | neg => simp only [Tape, Circuit.multiplications]; exact Fintype.card_eq_zero
  | mul =>
      change Fintype.card Bool = 2
      exact Fintype.card_bool
  | comp first second ihFirst ihSecond =>
      change Fintype.card (Tape first ⊕ Tape second) =
        2 * (first.multiplications + second.multiplications)
      rw [Fintype.card_sum, ihFirst, ihSecond]
      ring
  | pair left right ihLeft ihRight =>
      change Fintype.card (Tape left ⊕ Tape right) =
        2 * (left.multiplications + right.multiplications)
      rw [Fintype.card_sum, ihLeft, ihRight]
      ring
  | bundle branches ih =>
      change Fintype.card (Sigma fun j => Tape (branches j)) =
        2 * (∑ j, (branches j).multiplications)
      rw [Fintype.card_sigma]
      calc
        (∑ j, Fintype.card (Tape (branches j))) =
            ∑ j, 2 * (branches j).multiplications := by
          apply Finset.sum_congr rfl
          intro j hj
          exact ih j
        _ = 2 * ∑ j, (branches j).multiplications := by rw [Finset.mul_sum]
noncomputable def tapeValues {R : Type*} [Ring R] :
    {I O : Type} → (C : Circuit I O) → (I → R) → Tape C → R
  | _, _, .wire _, _, t => Empty.elim t
  | _, _, .zero, _, t => Empty.elim t
  | _, _, .integer _, _, t => Empty.elim t
  | _, _, .add, _, t => Empty.elim t
  | _, _, .neg, _, t => Empty.elim t
  | _, _, .mul, input, b => input b
  | _, _, @Circuit.comp _ _ _ _ first second, input, tape =>
      match tape with
      | Sum.inl firstTape => tapeValues first input firstTape
      | Sum.inr secondTape => tapeValues second (first.eval input) secondTape
  | _, _, .pair left right, input, tape =>
      match tape with
      | Sum.inl leftTape => tapeValues left input leftTape
      | Sum.inr rightTape => tapeValues right input rightTape
  | _, _, @Circuit.bundle _ _ _ _ branches, input, tape =>
      tapeValues (branches tape.1) input tape.2
end DivisionFree.Circuit
end
section
namespace DivisionFree.Circuit
universe u
variable {I J O P : Type}
structure Prepared (C : Circuit I O) where
  circuit : Circuit I (O ⊕ C.Tape)
  cost_eq : circuit.cost = C.cost
  multiplications_eq : circuit.multiplications = C.multiplications
  constantBits_eq : circuit.constantBits = C.constantBits
  correct : ∀ (R : Type u) [Ring R] (x : I → R),
    circuit.eval x = Sum.elim (C.eval x) (C.tapeValues x)
private def emptyPrepared (C : Circuit I O) [IsEmpty C.Tape] : Prepared.{u} C where
  circuit := .pair C .zero
  cost_eq := by simp
  multiplications_eq := by simp
  constantBits_eq := by simp [constantBits]
  correct R _ x := by
    funext o
    cases o with
    | inl o => rfl
    | inr t => exact isEmptyElim t
private def noTapePrepared (C : Circuit I O) (h : C.Tape = Empty) : Prepared.{u} C := by
  letI : IsEmpty C.Tape := h.symm ▸ (inferInstance : IsEmpty Empty)
  exact emptyPrepared C
private def mulPrepared : Prepared.{u} Circuit.mul where
  circuit := .pair .mul (.wire id)
  cost_eq := rfl
  multiplications_eq := rfl
  constantBits_eq := rfl
  correct _ _ _ := rfl
private noncomputable def compPrepared [Fintype J] [Fintype O]
    {F : Circuit I J} {G : Circuit J O}
    (A : Prepared.{u} F) (B : Prepared.{u} G) : Prepared.{u} (.comp F G) where
  circuit := .comp A.circuit
    (.comp (.pair (.comp (.wire Sum.inl) B.circuit) (.wire Sum.inr))
      (.wire fun o => match o with
        | .inl o => .inl (.inl o)
        | .inr (.inl t) => .inr t
        | .inr (.inr t) => .inl (.inr t)))
  cost_eq := by simp [A.cost_eq, B.cost_eq]
  multiplications_eq := by simp [A.multiplications_eq, B.multiplications_eq]
  constantBits_eq := by simp [constantBits, A.constantBits_eq, B.constantBits_eq]
  correct R _ x := by
    simp only [eval_comp_function, eval_pair_function, eval_wire_function, A.correct, B.correct]
    funext o
    cases o with
    | inl o => simp [tapeValues]
    | inr t => cases t <;> (simp [tapeValues]; try rfl)
private noncomputable def pairPrepared [Fintype O] [Fintype P]
    {F : Circuit I O} {G : Circuit I P}
    (A : Prepared.{u} F) (B : Prepared.{u} G) : Prepared.{u} (.pair F G) where
  circuit := .comp (.pair A.circuit B.circuit)
    (.wire fun o => match o with
      | .inl (.inl o) => .inl (.inl o)
      | .inl (.inr o) => .inr (.inl o)
      | .inr (.inl t) => .inl (.inr t)
      | .inr (.inr t) => .inr (.inr t))
  cost_eq := by simp [A.cost_eq, B.cost_eq]
  multiplications_eq := by simp [A.multiplications_eq, B.multiplications_eq]
  constantBits_eq := by simp [constantBits, A.constantBits_eq, B.constantBits_eq]
  correct R _ x := by
    simp only [eval_comp_function, eval_pair_function, eval_wire_function, A.correct, B.correct]
    funext o
    cases o with
    | inl o => cases o <;> rfl
    | inr t => cases t <;> rfl
private def branchSelect [DecidableEq J] (C : J → Circuit I O) (j : J) :
    O ⊕ (Sigma fun l => (C l).Tape) → Option (O ⊕ (C j).Tape)
  | .inl o => some (.inl o)
  | .inr ⟨l, t⟩ => if h : l = j then some (.inr (h ▸ t)) else none
private noncomputable def bundlePrepared [Fintype J] [Fintype (J × O)]
    (C : J → Circuit I O) (A : ∀ j, Prepared.{u} (C j)) : Prepared.{u} (.bundle C) := by
  classical
  let T := Sigma fun j => (C j).Tape
  letI : Fintype (J × (O ⊕ T)) :=
    Fintype.ofEquiv ((J × O) ⊕ (J × T)) (Equiv.prodSumDistrib J O T).symm
  let branch (j : J) : Circuit I (O ⊕ T) := by
    letI : Fintype O := Fintype.ofInjective (fun o : O => (j, o))
      (by intro a b h; exact congrArg Prod.snd h)
    exact .comp (A j).circuit (partialWire (branchSelect C j))
  refine
    { circuit := .comp (.bundle branch)
        (.wire fun o => match o with
          | .inl (j, o) => (j, .inl o)
          | .inr t => (t.1, .inr t))
      cost_eq := ?_
      multiplications_eq := ?_
      constantBits_eq := ?_
      correct := ?_ }
  · simp [branch, (A _).cost_eq]
  · simp [branch, (A _).multiplications_eq]
  · simp [branch, constantBits, (A _).constantBits_eq]
  · intro R _ x
    have hleft (j : J) (o : O) : (branch j).eval x (.inl o) = (C j).eval x o := by
      simp only [branch, eval_comp, partialWire_eval, branchSelect, Option.elim_some]
      exact congrFun ((A j).correct R x) (.inl o)
    have hright (j : J) (t : (C j).Tape) :
        (branch j).eval x (.inr ⟨j, t⟩) = (C j).tapeValues x t := by
      simp only [branch, eval_comp, partialWire_eval, branchSelect]
      exact congrFun ((A j).correct R x) (.inr t)
    funext o
    cases o with
    | inl o =>
        rcases o with ⟨j, o⟩
        simpa only [eval_comp, eval_wire, eval_bundle, Sum.elim_inl] using hleft j o
    | inr t =>
        rcases t with ⟨j, t⟩
        simp only [eval_comp, eval_wire, eval_bundle]
        exact hright j t
noncomputable def prepare (C : Circuit I O) : [Fintype O] → Prepared.{u} C := by
  induction C with
  | wire select => intro _; exact noTapePrepared (.wire select) rfl
  | zero => intro _; exact noTapePrepared .zero rfl
  | integer z => intro _; exact noTapePrepared (.integer z) rfl
  | add => intro _; exact noTapePrepared .add rfl
  | neg => intro _; exact noTapePrepared .neg rfl
  | mul => intro _; exact mulPrepared
  | comp first second ihFirst ihSecond =>
      intro _
      exact compPrepared ihFirst ihSecond
  | @pair I O P first second ihFirst ihSecond =>
      intro _
      letI : Fintype O := Fintype.ofInjective (Sum.inl : O → O ⊕ P) Sum.inl_injective
      letI : Fintype P := Fintype.ofInjective (Sum.inr : P → O ⊕ P) Sum.inr_injective
      exact pairPrepared ihFirst ihSecond
  | @bundle I J O inst branches ih =>
      intro _
      exact bundlePrepared branches (fun j => by
        letI : Fintype O := Fintype.ofInjective (fun o : O => (j, o))
          (by intro a b h; exact congrArg Prod.snd h)
        exact ih j)
end DivisionFree.Circuit
end
section
namespace DivisionFree.Circuit
open LinearCircuit
def multiplicationDifferential : LinearCircuit Bool Bool PUnit :=
  .comp
    (.pair
      (.comp (.wire (fun _ : PUnit => true)) (.scale false))
      (.comp (.wire (fun _ : PUnit => false)) (.scale true)))
    (.comp
      (.wire (fun b : Bool => if b then Sum.inr PUnit.unit else Sum.inl PUnit.unit))
      .add)
def differential : {I O : Type} → (C : Circuit I O) → LinearCircuit (Tape C) I O
  | _, _, .wire select => .wire select
  | _, _, .zero => .zero
  | _, _, .integer _ => .zero
  | _, _, .add => .add
  | _, _, .neg => .neg
  | _, _, .mul => multiplicationDifferential
  | _, _, @Circuit.comp _ _ _ _ first second =>
      .comp (mapParams (K := Tape first) (L := Tape first ⊕ Tape second)
          Sum.inl (differential first))
        (mapParams (K := Tape second) (L := Tape first ⊕ Tape second)
          Sum.inr (differential second))
  | _, _, .pair left right =>
      .pair (mapParams (K := Tape left) (L := Tape left ⊕ Tape right)
          Sum.inl (differential left))
        (mapParams (K := Tape right) (L := Tape left ⊕ Tape right)
          Sum.inr (differential right))
  | _, _, @Circuit.bundle _ J _ _ branches =>
      .bundle (fun j => mapParams (K := Tape (branches j))
        (L := Sigma (fun k : J => Tape (branches k)))
        (fun t : Tape (branches j) => (⟨j, t⟩ : Sigma (fun k : J => Tape (branches k))))
        (differential (branches j)))
private theorem tapeValues_comp {I J O : Type} [Fintype J] {R : Type*} [Ring R]
    (first : Circuit I J) (second : Circuit J O) (x : I → R) :
    tapeValues (Circuit.comp first second) x =
      fun t : Tape first ⊕ Tape second =>
        match t with
        | .inl t => tapeValues first x t
        | .inr t => tapeValues second (first.eval x) t := by
  funext t
  cases t <;> rfl
private theorem tapeValues_pair {I O P : Type} {R : Type*} [Ring R]
    (left : Circuit I O) (right : Circuit I P) (x : I → R) :
    tapeValues (Circuit.pair left right) x =
      fun t : Tape left ⊕ Tape right =>
        match t with
        | .inl t => tapeValues left x t
        | .inr t => tapeValues right x t := by
  funext t
  cases t <;> rfl
private theorem tapeValues_bundle {I J O : Type} [Fintype J] {R : Type*} [Ring R]
    (branches : J → Circuit I O) (x : I → R) :
    tapeValues (Circuit.bundle branches) x =
      fun t : Sigma (fun j : J => Tape (branches j)) =>
        tapeValues (branches t.1) x t.2 := by
  funext t
  rfl
theorem differential_cost {I O : Type} (C : Circuit I O) :
    (differential C).cost = C.additions + C.negations + 3 * C.multiplications := by
  induction C with
  | wire _ => simp [differential, LinearCircuit.cost, Circuit.additions,
      Circuit.negations, Circuit.multiplications]
  | zero => simp [differential, LinearCircuit.cost, Circuit.additions,
      Circuit.negations, Circuit.multiplications]
  | integer _ => simp [differential, LinearCircuit.cost, Circuit.additions,
      Circuit.negations, Circuit.multiplications]
  | add => simp [differential, LinearCircuit.cost, Circuit.additions,
      Circuit.negations, Circuit.multiplications]
  | neg => simp [differential, LinearCircuit.cost, Circuit.additions,
      Circuit.negations, Circuit.multiplications]
  | mul => simp [differential, multiplicationDifferential, LinearCircuit.cost,
      Circuit.additions, Circuit.negations, Circuit.multiplications]
  | comp first second ihFirst ihSecond =>
      simp [differential, Tape, LinearCircuit.cost, LinearCircuit.cost_mapParams,
        Circuit.additions, Circuit.negations, Circuit.multiplications,
        ihFirst, ihSecond]
      ring_nf
  | pair left right ihLeft ihRight =>
      simp [differential, Tape, LinearCircuit.cost, LinearCircuit.cost_mapParams,
        Circuit.additions, Circuit.negations, Circuit.multiplications,
        ihLeft, ihRight]
      ring_nf
  | bundle branches ih =>
      change ∑ j, (mapParams (K := Tape (branches j))
        (L := Sigma (fun k : _ => Tape (branches k)))
        (fun t : Tape (branches j) => ⟨j, t⟩)
        (differential (branches j))).cost = _
      simp_rw [LinearCircuit.cost_mapParams]
      calc
        (∑ j, (branches j).differential.cost) =
            ∑ j, ((branches j).additions + (branches j).negations +
              3 * (branches j).multiplications) := by
          apply Finset.sum_congr rfl
          intro j hj
          exact ih j
        _ = _ := by
          simp [Circuit.additions, Circuit.negations, Circuit.multiplications,
            Finset.sum_add_distrib, Finset.mul_sum]
theorem differential_multiplications {I O : Type} (C : Circuit I O) :
    (differential C).multiplications = 2 * C.multiplications := by
  induction C with
  | wire _ => simp [differential, LinearCircuit.multiplications, Circuit.multiplications]
  | zero => simp [differential, LinearCircuit.multiplications, Circuit.multiplications]
  | integer _ => simp [differential, LinearCircuit.multiplications, Circuit.multiplications]
  | add => simp [differential, LinearCircuit.multiplications, Circuit.multiplications]
  | neg => simp [differential, LinearCircuit.multiplications, Circuit.multiplications]
  | mul => simp [differential, multiplicationDifferential,
      LinearCircuit.multiplications, Circuit.multiplications]
  | comp first second ihFirst ihSecond =>
      simp [differential, Tape, LinearCircuit.multiplications,
        LinearCircuit.multiplications_mapParams, Circuit.multiplications,
        ihFirst, ihSecond]
      ring_nf
  | pair left right ihLeft ihRight =>
      simp [differential, Tape, LinearCircuit.multiplications,
        LinearCircuit.multiplications_mapParams, Circuit.multiplications,
        ihLeft, ihRight]
      ring_nf
  | bundle branches ih =>
      simp [differential, Tape, LinearCircuit.multiplications,
        LinearCircuit.multiplications_mapParams, Circuit.multiplications, ih,
        Finset.mul_sum]
theorem differential_eval_coeff_one {I O : Type} {R : Type*} [CommRing R]
    (C : Circuit I O) (x : I → Polynomial R) (o : O) :
    (C.eval x o).coeff 1 =
      (differential C).eval
        (tapeValues C (fun i => (x i).coeff 0))
        (fun i => (x i).coeff 1) o := by
  induction C with
  | wire select => rfl
  | zero => simp [differential]
  | integer z => exact PolynomialArithmetic.coeff_one_int z
  | add => simp [differential]
  | neg => simp [differential]
  | mul =>
      rw [Circuit.eval_mul]
      rw [PolynomialArithmetic.coeff_one_mul]
      simp [differential, multiplicationDifferential, tapeValues,
        LinearCircuit.eval]
      ring
  | comp first second ihFirst ihSecond =>
      rw [Circuit.eval_comp, ihSecond]
      simp only [differential, LinearCircuit.eval_comp]
      have hzero : first.eval (fun i => (x i).coeff 0) =
          fun j => (first.eval x j).coeff 0 := by
        funext j
        exact (eval_coeff_zero first x j).symm
      have hfirst : (differential first).eval
          (tapeValues first (fun i => (x i).coeff 0))
          (fun i => (x i).coeff 1) = fun j => (first.eval x j).coeff 1 := by
        funext j
        exact (ihFirst x j).symm
      rw [tapeValues_comp]
      erw [LinearCircuit.eval_comp, LinearCircuit.eval_mapParams, LinearCircuit.eval_mapParams]
      have hparamsL :
          (fun t : Tape first ⊕ Tape second =>
            match t with
            | .inl t => tapeValues first (fun i => (x i).coeff 0) t
            | .inr t => tapeValues second (first.eval (fun i => (x i).coeff 0)) t) ∘
              Sum.inl = tapeValues first (fun i => (x i).coeff 0) := by
        funext t
        rfl
      have hparamsR :
          (fun t : Tape first ⊕ Tape second =>
            match t with
            | .inl t => tapeValues first (fun i => (x i).coeff 0) t
            | .inr t => tapeValues second (first.eval (fun i => (x i).coeff 0)) t) ∘
              Sum.inr = tapeValues second (first.eval (fun i => (x i).coeff 0)) := by
        funext t
        rfl
      erw [hparamsL, hparamsR]
      rw [hzero, hfirst]
  | pair left right ihLeft ihRight =>
      cases o with
      | inl o =>
          rw [Circuit.eval_pair_inl, ihLeft]
          simp only [differential, LinearCircuit.eval_pair_inl]
          rw [tapeValues_pair]
          first | erw [LinearCircuit.eval_pair_inl, LinearCircuit.eval_mapParams] | erw [LinearCircuit.eval_pair_inr, LinearCircuit.eval_mapParams]
          rfl
      | inr o =>
          rw [Circuit.eval_pair_inr, ihRight]
          simp only [differential, LinearCircuit.eval_pair_inr]
          rw [tapeValues_pair]
          first | erw [LinearCircuit.eval_pair_inl, LinearCircuit.eval_mapParams] | erw [LinearCircuit.eval_pair_inr, LinearCircuit.eval_mapParams]
          rfl
  | bundle branches ih =>
      rw [Circuit.eval_bundle, ih]
      simp only [differential, LinearCircuit.eval_bundle]
      rw [tapeValues_bundle]
      erw [LinearCircuit.eval_bundle, LinearCircuit.eval_mapParams]
      rfl
end DivisionFree.Circuit
end
section
namespace DivisionFree.Circuit
open Matrix
universe u
variable {P : Type} [Fintype P] {n m : ℕ}
noncomputable def parameterPreparation (C : Circuit (P ⊕ Fin n) (Fin m)) :
    Circuit P (Fin (Fintype.card C.Tape)) :=
  .comp (.pair (.wire id) (.zero : Circuit P (Fin n)))
    (.comp (prepare.{u} C).circuit
      (.wire fun j => Sum.inr ((Fintype.equivFin C.Tape).symm j)))
theorem parameterPreparation_cost (C : Circuit (P ⊕ Fin n) (Fin m)) :
    (parameterPreparation.{u} C).cost = C.cost := by
  simp only [parameterPreparation, comp_cost, pair_cost, wire_cost, zero_cost,
    Nat.zero_add, Nat.add_zero]
  exact (prepare.{u} C).cost_eq
theorem parameterPreparation_multiplications (C : Circuit (P ⊕ Fin n) (Fin m)) :
    (parameterPreparation.{u} C).multiplications = C.multiplications := by
  simp only [parameterPreparation, comp_multiplications, pair_multiplications,
    wire_multiplications, zero_multiplications, Nat.zero_add, Nat.add_zero]
  exact (prepare.{u} C).multiplications_eq
theorem parameterPreparation_constantBits (C : Circuit (P ⊕ Fin n) (Fin m)) :
    (parameterPreparation.{u} C).constantBits = C.constantBits := by
  simp only [parameterPreparation, comp_constantBits, constantBits,
    Nat.zero_add, Nat.add_zero]
  exact (prepare.{u} C).constantBits_eq
theorem parameterPreparation_eval (C : Circuit (P ⊕ Fin n) (Fin m))
    {R : Type u} [Ring R] (a : P → R) (j : Fin (Fintype.card C.Tape)) :
    (parameterPreparation.{u} C).eval a j =
      C.tapeValues (Sum.elim a (fun _ => 0)) ((Fintype.equivFin C.Tape).symm j) := by
  simp only [parameterPreparation, eval_comp_function, eval_pair_function,
    eval_wire_function, eval_zero_function]
  exact congrFun ((prepare.{u} C).correct R (Sum.elim a (fun _ => 0)))
    (Sum.inr ((Fintype.equivFin C.Tape).symm j))
noncomputable def linearizedSyntax (C : Circuit (P ⊕ Fin n) (Fin m)) :
    LinearCircuit (Fin (Fintype.card C.Tape)) (Fin n) (Fin m) :=
  .comp (.pair .zero (.wire id))
    (LinearCircuit.mapParams (Fintype.equivFin C.Tape) C.differential)
theorem linearizedSyntax_cost (C : Circuit (P ⊕ Fin n) (Fin m)) :
    (linearizedSyntax C).cost = C.additions + C.negations + 3 * C.multiplications := by
  simp only [linearizedSyntax, LinearCircuit.cost, LinearCircuit.cost_mapParams,
    differential_cost, Nat.zero_add]
theorem linearizedSyntax_multiplications (C : Circuit (P ⊕ Fin n) (Fin m)) :
    (linearizedSyntax C).multiplications = 2 * C.multiplications := by
  simp only [linearizedSyntax, LinearCircuit.multiplications,
    LinearCircuit.multiplications_mapParams, differential_multiplications, Nat.zero_add]
noncomputable def linearizedProgram (C : Circuit (P ⊕ Fin n) (Fin m)) :
    LinearStraightLine.Program (Fintype.card C.Tape) n m :=
  LinearCircuit.toProgram.{u} (linearizedSyntax C)
theorem linearizedProgram_cost (C : Circuit (P ⊕ Fin n) (Fin m)) :
    (linearizedProgram.{u} C).cost = C.additions + C.negations + 3 * C.multiplications := by
  rw [linearizedProgram, LinearCircuit.toProgram_cost, linearizedSyntax_cost]
theorem linearizedProgram_multiplications (C : Circuit (P ⊕ Fin n) (Fin m)) :
    (linearizedProgram.{u} C).compile.multiplications = 2 * C.multiplications := by
  rw [linearizedProgram, LinearCircuit.toProgram_compile_multiplications,
    linearizedSyntax_multiplications]
theorem linearizedProgram_eval (C : Circuit (P ⊕ Fin n) (Fin m))
    {R : Type u} [CommRing R] (a : P → R) (x : Fin n → R) :
    (linearizedProgram.{u} C).eval ((parameterPreparation.{u} C).eval a) x =
      C.differential.eval (C.tapeValues (Sum.elim a (fun _ => 0)))
        (Sum.elim (fun _ => 0) x) := by
  rw [linearizedProgram, LinearCircuit.toProgram_eval]
  change (LinearCircuit.mapParams (Fintype.equivFin C.Tape) C.differential).eval
    ((parameterPreparation.{u} C).eval a) (Sum.elim (fun _ => 0) x) = _
  have hp : ((parameterPreparation.{u} C).eval a) ∘ (Fintype.equivFin C.Tape) =
      C.tapeValues (Sum.elim a (fun _ => 0)) := by
    funext t
    simp only [Function.comp_apply, parameterPreparation_eval, Equiv.symm_apply_apply]
  rw [LinearCircuit.eval_mapParams, hp]
noncomputable def linearizationInput {R : Type*} [CommRing R] (a : P → R) (x : Fin n → R) :
    P ⊕ Fin n → Polynomial R :=
  Sum.elim (fun p => Polynomial.C (a p)) (fun i => Polynomial.C (x i) * Polynomial.X)
theorem linearizedProgram_coeff_one (C : Circuit (P ⊕ Fin n) (Fin m))
    {R : Type u} [CommRing R] (a : P → R) (x : Fin n → R) (j : Fin m) :
    (linearizedProgram.{u} C).eval ((parameterPreparation.{u} C).eval a) x j =
      (C.eval (linearizationInput a x) j).coeff 1 := by
  rw [linearizedProgram_eval, differential_eval_coeff_one]
  have hz : (fun i => (linearizationInput a x i).coeff 0) = Sum.elim a (fun _ => 0) := by
    funext i
    cases i <;> simp [linearizationInput]
  have ho : (fun i => (linearizationInput a x i).coeff 1) = Sum.elim (fun _ => 0) x := by
    funext i
    cases i <;> simp [linearizationInput]
  rw [hz, ho]
def RightHomogeneous (C : Circuit (P ⊕ Fin n) (Fin m)) : Prop :=
  ∀ (R : Type u) [CommRing R] (a : P → R) (r : R) (x : Fin n → R),
    C.eval (Sum.elim a (fun i => r * x i)) = fun j => r * C.eval (Sum.elim a x) j
omit [Fintype P] in
theorem coeff_one_of_homogeneous (C : Circuit (P ⊕ Fin n) (Fin m))
    (hC : RightHomogeneous.{u} C) {R : Type u} [CommRing R]
    (a : P → R) (x : Fin n → R) (j : Fin m) :
    (C.eval (linearizationInput a x) j).coeff 1 = C.eval (Sum.elim a x) j := by
  have h := congrFun (hC (Polynomial R) (fun p => Polynomial.C (a p)) Polynomial.X
    (fun i => Polynomial.C (x i))) j
  have hin : (Sum.elim (fun p => Polynomial.C (a p))
      (fun i => Polynomial.X * Polynomial.C (x i))) = linearizationInput a x := by
    funext i
    cases i with
    | inl p => rfl
    | inr i => exact mul_comm _ _
  rw [hin] at h
  have hmap : C.eval (Sum.elim (fun p => Polynomial.C (a p)) (fun i => Polynomial.C (x i))) j =
      Polynomial.C (C.eval (Sum.elim a x) j) := by
    have hfun : (fun i => Polynomial.C (Sum.elim a x i)) =
        Sum.elim (fun p => Polynomial.C (a p)) (fun i => Polynomial.C (x i)) := by
      funext i
      cases i <;> rfl
    simpa only [hfun] using
      (eval_map Polynomial.C C (Sum.elim a x) j).symm
  rw [h, hmap]
  simp
theorem linearizedProgram_correct (C : Circuit (P ⊕ Fin n) (Fin m))
    (hC : RightHomogeneous.{u} C) {R : Type u} [CommRing R]
    (a : P → R) (x : Fin n → R) :
    (linearizedProgram.{u} C).eval ((parameterPreparation.{u} C).eval a) x =
      C.eval (Sum.elim a x) := by
  funext j
  rw [linearizedProgram_coeff_one, coeff_one_of_homogeneous C hC]
noncomputable def preparedForward (C : Circuit (P ⊕ Fin n) (Fin m)) :
    Circuit (P ⊕ Fin n) (Fin m) :=
  .comp (.pair (.comp (.wire Sum.inl) (parameterPreparation.{u} C)) (.wire Sum.inr))
    (linearizedProgram.{u} C).compile
theorem preparedForward_cost_le (C : Circuit (P ⊕ Fin n) (Fin m)) :
    (preparedForward.{u} C).cost ≤ 4 * C.cost := by
  simp only [preparedForward, comp_cost, pair_cost, wire_cost, Nat.zero_add,
    Nat.add_zero, parameterPreparation_cost, LinearStraightLine.Program.compile_cost,
    linearizedProgram_cost]
  unfold cost
  omega
theorem preparedForward_multiplications (C : Circuit (P ⊕ Fin n) (Fin m)) :
    (preparedForward.{u} C).multiplications = 3 * C.multiplications := by
  simp only [preparedForward, comp_multiplications, pair_multiplications,
    wire_multiplications, Nat.zero_add, Nat.add_zero, parameterPreparation_multiplications,
    linearizedProgram_multiplications]
  omega
theorem preparedForward_constantBits (C : Circuit (P ⊕ Fin n) (Fin m)) :
    (preparedForward.{u} C).constantBits = C.constantBits := by
  simp only [preparedForward, comp_constantBits, constantBits, Nat.zero_add,
    Nat.add_zero, parameterPreparation_constantBits,
    LinearStraightLine.Program.compile_constantBits]
theorem preparedForward_correct (C : Circuit (P ⊕ Fin n) (Fin m))
    (hC : RightHomogeneous.{u} C) {R : Type u} [CommRing R]
    (a : P → R) (x : Fin n → R) :
    (preparedForward.{u} C).eval (Sum.elim a x) = C.eval (Sum.elim a x) := by
  simp only [preparedForward, eval_comp_function, eval_pair_function,
    eval_wire_function, Sum.elim_inl, Sum.elim_inr,
    LinearStraightLine.Program.compile_eval]
  exact linearizedProgram_correct C hC a x
noncomputable def preparedTranspose (C : Circuit (P ⊕ Fin n) (Fin m)) :
    Circuit (P ⊕ Fin m) (Fin n) :=
  .comp (.pair (.comp (.wire Sum.inl) (parameterPreparation.{u} C)) (.wire Sum.inr))
    (linearizedProgram.{u} C).transposeCircuit
theorem preparedTranspose_cost_le (C : Circuit (P ⊕ Fin n) (Fin m)) :
    (preparedTranspose.{u} C).cost ≤ 7 * C.cost + m := by
  have ht := (linearizedProgram.{u} C).transposeCircuit_cost
  rw [linearizedProgram_cost] at ht
  simp only [preparedTranspose, comp_cost, pair_cost, wire_cost, Nat.zero_add,
    Nat.add_zero, parameterPreparation_cost]
  unfold cost at ht ⊢
  omega
theorem preparedTranspose_multiplications (C : Circuit (P ⊕ Fin n) (Fin m)) :
    (preparedTranspose.{u} C).multiplications = 3 * C.multiplications := by
  simp only [preparedTranspose, comp_multiplications, pair_multiplications,
    wire_multiplications, Nat.zero_add, Nat.add_zero, parameterPreparation_multiplications,
    LinearStraightLine.Program.transposeCircuit_multiplications,
    linearizedProgram_multiplications]
  omega
theorem preparedTranspose_constantBits (C : Circuit (P ⊕ Fin n) (Fin m)) :
    (preparedTranspose.{u} C).constantBits = C.constantBits := by
  simp only [preparedTranspose, comp_constantBits, constantBits, Nat.zero_add,
    Nat.add_zero, parameterPreparation_constantBits,
    LinearStraightLine.Program.transposeCircuit_constantBits]
theorem preparedTranspose_eval (C : Circuit (P ⊕ Fin n) (Fin m))
    {R : Type u} [CommRing R] (a : P → R) (y : Fin m → R) :
    (preparedTranspose.{u} C).eval (Sum.elim a y) =
      (linearizedProgram.{u} C).transposeCircuit.eval
        (Sum.elim ((parameterPreparation.{u} C).eval a) y) := by
  simp only [preparedTranspose, eval_comp_function, eval_pair_function,
    eval_wire_function, Sum.elim_inl, Sum.elim_inr]
theorem preparedTranspose_adjoint (C : Circuit (P ⊕ Fin n) (Fin m))
    (hC : RightHomogeneous.{u} C) {R : Type u} [CommRing R]
    (a : P → R) (x : Fin n → R) (y : Fin m → R) :
    C.eval (Sum.elim a x) ⬝ᵥ y = x ⬝ᵥ (preparedTranspose.{u} C).eval (Sum.elim a y) := by
  rw [← linearizedProgram_correct C hC a x, preparedTranspose_eval]
  exact (linearizedProgram.{u} C).transposeCircuit_adjoint _ x y
end DivisionFree.Circuit
end


