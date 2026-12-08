-- Prove2me | Definitions.hex_6b.hex_d9.Def_Section5Verified_HermiteWordCircuit
-- name    : Section5Verified_HermiteWordCircuit
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-08T10:41:15.78364+00:00
-- url     : https://prove2.me/theorems/6bd9d40d-4c42-5130-b58b-c53082ef154b
-- title:
--   Finite-word Boolean circuit instructions
-- statement:
--   A topologically ordered Boolean circuit prefix and its signed integer word interface. A certified word instruction records the induced integer operation, its finite-word precondition, the gate count, and preservation of prior circuit wires.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, https://arxiv.org/abs/2510.04929, Lemma 23 and its proof

import Mathlib
import Definitions.hex_68.hex_65.Def_Section5Verified_HermiteArithmetic
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical

open QAlgorithms
set_option autoImplicit false

namespace HermiteWordCircuit

/-- A topologically ordered prefix of the program, with safe wire references. -/
structure Prefix (n : ℕ) where
  gates : List BoolGate
  valid : ∀ i : Fin gates.length, (gates.get i).a < n+i ∧
    ((gates.get i).op = .not ∨ (gates.get i).b < n+i)

abbrev Wire {n : ℕ} (P : Prefix n) := Fin (n+P.gates.length)

namespace Prefix

def empty (n : ℕ) : Prefix n := ⟨[], fun i => Fin.elim0 i⟩

def toCircuit {n m : ℕ} (P : Prefix n) (outs : Fin m → Wire P) : BoolCircuit n m :=
  ⟨P.gates, fun i => (outs i).val⟩

theorem toCircuit_valid {n m : ℕ} (P : Prefix n) (outs : Fin m → Wire P) :
    (P.toCircuit outs).WellFormed :=
  ⟨P.valid, fun i => (outs i).isLt⟩

def exec (vals : List Bool) (g : BoolGate) : List Bool := vals ++ [g.value vals]

def values {n : ℕ} (P : Prefix n) (input : Fin n → Bool) : List Bool :=
  P.gates.foldl exec (List.ofFn input)

theorem run_length (gs : List BoolGate) (vs : List Bool) :
    (gs.foldl exec vs).length = vs.length+gs.length := by
  induction gs generalizing vs with
  | nil => simp
  | cons g gs ih => simp [exec, ih, Nat.add_assoc, Nat.add_comm 1]

theorem values_length {n : ℕ} (P : Prefix n) (input : Fin n → Bool) :
    (P.values input).length = n+P.gates.length := by
  simp [values,run_length]

def bit {n : ℕ} (P : Prefix n) (input : Fin n → Bool) (w : Wire P) : Bool :=
  (P.values input).getD w.val false

def append {n : ℕ} (P : Prefix n) (op : BoolOp) (a b : Wire P) : Prefix n where
  gates := P.gates ++ [⟨op,a,b⟩]
  valid i := by
    by_cases h : i.val < P.gates.length
    · simpa only [List.get_eq_getElem, List.getElem_append_left h] using P.valid ⟨i.val,h⟩
    · have h' : i.val = P.gates.length := by
        have hi := i.isLt
        simp at hi
        omega
      have hg : (P.gates ++ [(⟨op,a,b⟩ : BoolGate)]).get i = (⟨op,a,b⟩ : BoolGate) := by
        simp only [List.get_eq_getElem,h']
        rw [List.getElem_append_right (le_refl _)]
        simpa
      rw [hg]
      exact ⟨by simpa only [h'] using a.isLt,Or.inr (by simpa only [h'] using b.isLt)⟩

theorem append_length {n : ℕ} (P : Prefix n) (op : BoolOp) (a b : Wire P) :
    (P.append op a b).gates.length = P.gates.length+1 := by simp [append]

def lift {n : ℕ} (P : Prefix n) (op : BoolOp) (a b : Wire P) (w : Wire P) :
    Wire (P.append op a b) :=
  ⟨w.val, by rw [append_length]; have := w.isLt; omega⟩

def last {n : ℕ} (P : Prefix n) (op : BoolOp) (a b : Wire P) :
    Wire (P.append op a b) :=
  ⟨n+P.gates.length, by rw [append_length]; omega⟩

theorem append_values {n : ℕ} (P : Prefix n) (op : BoolOp) (a b : Wire P)
    (input : Fin n → Bool) :
    (P.append op a b).values input =
      P.values input ++ [(⟨op,a,b⟩ : BoolGate).value (P.values input)] := by
  simp [values,append,List.foldl_append,exec]

@[simp] theorem lift_bit {n : ℕ} (P : Prefix n) (op : BoolOp) (a b w : Wire P)
    (input : Fin n → Bool) :
    (P.append op a b).bit input (P.lift op a b w) = P.bit input w := by
  unfold bit
  rw [append_values]
  apply List.getD_append
  rw [values_length]
  exact w.isLt

@[simp] theorem last_bit {n : ℕ} (P : Prefix n) (op : BoolOp) (a b : Wire P)
    (input : Fin n → Bool) :
    (P.append op a b).bit input (P.last op a b) =
      match op with
      | .and => P.bit input a && P.bit input b
      | .or => P.bit input a || P.bit input b
      | .not => !P.bit input a := by
  unfold bit
  rw [append_values]
  change ((P.values input) ++ [_]).getD (n+P.gates.length) false = _
  have h := values_length P input
  rw [List.getD_append_right _ _ _ _ h.le,show n+P.gates.length-(P.values input).length = 0 by omega]
  cases op <;> rfl

theorem starts_with_inputs {n : ℕ} (P : Prefix n) (input : Fin n → Bool) (i : Fin n) :
    P.bit input ⟨i, by have := i.isLt; omega⟩ = input i := by
  have H (gs : List BoolGate) (xs : List Bool) (j : ℕ) (hj : j < xs.length) :
      (gs.foldl exec xs).getD j false = xs.getD j false := by
    induction gs generalizing xs with
    | nil => rfl
    | cons h t ih =>
        rw [List.foldl_cons,ih]
        · exact List.getD_append _ _ _ _ hj
        · simp [exec]; omega
  unfold bit values
  rw [H _ _ _ (by simpa using i.isLt)]
  simp

def digit (x : Bool) : ℕ := if x then 1 else 0

def valueLE : {m : ℕ} → (Fin m → Bool) → ℕ
  | 0, _ => 0
  | m+1, w => digit (w 0)+2*valueLE (fun i : Fin m => w i.succ)

abbrev SignedWord {n : ℕ} (P : Prefix n) (m : ℕ) := Fin (m+1) → Wire P

def signedValue {m : ℕ} (x : Fin (m+1) → Bool) : ℤ :=
  if x 0 then -(valueLE (fun i : Fin m => x i.succ):ℤ)
  else (valueLE (fun i : Fin m => x i.succ):ℤ)

/-- Specification of a reusable word operation on a topologically ordered gate prefix. -/
structure CertifiedWordOp (m arity : ℕ) where
  value : (Fin arity → ℤ) → ℤ
  valid : (Fin arity → ℤ) → Prop
  cost : ℕ
  extend : ∀ {n}, (P : Prefix n) → (zero one : Wire P) → (Fin arity → SignedWord P m) →
    Σ Q : Prefix n, (Wire P → Wire Q) × SignedWord Q m
  size_bound : ∀ {n} (P : Prefix n) (zero one : Wire P) (a : Fin arity → SignedWord P m),
    (extend P zero one a).1.gates.length ≤ P.gates.length+cost
  preserve : ∀ {n} (P : Prefix n) (zero one w : Wire P) (a : Fin arity → SignedWord P m)
    (x : Fin n → Bool), let T := extend P zero one a
    T.1.bit x (T.2.1 w) = P.bit x w
  correct : ∀ {n} (P : Prefix n) (zero one : Wire P) (a : Fin arity → SignedWord P m)
    (x : Fin n → Bool), P.bit x zero=false → P.bit x one=true →
      let v := fun i => signedValue (P.bit x ∘ a i)
      valid v → let T := extend P zero one a
      signedValue (T.1.bit x ∘ T.2.2) = value v

structure WordInstruction (m : ℕ) where
  arity : ℕ
  op : CertifiedWordOp m arity
  read : Fin arity → ℕ
  write : ℕ

abbrev WordState {n : ℕ} (P : Prefix n) (m : ℕ) := ℕ → SignedWord P m

def emitWordInstruction {n m : ℕ} (P : Prefix n) (zero one : Wire P)
    (regs : WordState P m) (i : WordInstruction m) :
    Σ Q : Prefix n, (Wire P → Wire Q) × WordState Q m :=
  let T := i.op.extend P zero one (regs ∘ i.read)
  ⟨T.1,T.2.1,Function.update (fun j => T.2.1 ∘ regs j) i.write T.2.2⟩

def emitWordProgram {n m : ℕ} (P : Prefix n) (zero one : Wire P)
    (regs : WordState P m) (code : List (WordInstruction m)) :
    Σ Q : Prefix n, (Wire P → Wire Q) × WordState Q m :=
  match code with
  | [] => ⟨P,id,regs⟩
  | i::is =>
      let S := emitWordInstruction P zero one regs i
      let T := emitWordProgram S.1 (S.2.1 zero) (S.2.1 one) S.2.2 is
      ⟨T.1,T.2.1 ∘ S.2.1,T.2.2⟩

def runWordInstruction {m : ℕ} (regs : ℕ → ℤ) (i : WordInstruction m) : ℕ → ℤ :=
  Function.update regs i.write (i.op.value (regs ∘ i.read))

def runWordProgram {m : ℕ} (regs : ℕ → ℤ) (code : List (WordInstruction m)) : ℕ → ℤ :=
  code.foldl runWordInstruction regs

def WordProgramSafe {m : ℕ} (regs : ℕ → ℤ) : List (WordInstruction m) → Prop
  | [] => True
  | i::is => i.op.valid (regs ∘ i.read) ∧ WordProgramSafe (runWordInstruction regs i) is


/-- A lowered instruction preserves the abstract trace transition and is usable
on every register store accepted by its finite-word specification. -/
def Implements {m : ℕ} (j : WordInstruction m)
    (i : Section5Verified.HermiteArithmetic.Instruction) : Prop :=
  (∀ u, runWordInstruction u j = i.step u) ∧
  (∀ u, j.op.valid (u ∘ j.read) ↔ i.op.fits m u) ∧
  j.op.cost ≤ 64*(m+1)^2

end Prefix
end HermiteWordCircuit


