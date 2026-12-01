-- Prove2me | solution 1 for ExactDFT.scalar_circuit_gate_count_transfer
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T18:36:25.255208+00:00
-- url     : https://prove2.me/submissions/c6c2bac7-bb35-4580-b7a4-2f39ffad90c3

import Mathlib
import Definitions.hex_50.hex_e1.Def_ExactFourier
import Definitions.hex_30.hex_2a.Def_ExactDFT_CircuitModel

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

theorem _root_.solution (n : ℕ) (hn : 0 < n) (p : OAI.ExactFourier.Circuit n) :
    ∃ q : Circuit ℂ (Fin n) (Fin n) p.size,
      ∀ (x : Fin n → ℂ) (i : Fin n), q.eval x i = p.eval x i := ⟨LegacyTransfer.compileCircuit ⟨0, hn⟩ p, LegacyTransfer.compileCircuit_eval ⟨0, hn⟩ p⟩

end ExactDFT
