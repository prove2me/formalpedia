-- Prove2me | Definitions.hex_ac.hex_73.Def_SscBitControl
-- name    : SscBitControl
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:00.364174+00:00
-- url     : https://prove2.me/theorems/ac733861-aa03-5978-ad2c-c58c3e26d79c
-- title:
--   Boolean registers compiled into finite TM control
-- statement:
--   The actual register valuation is stored in finite control. Each instruction is simulated with the same effect on the stack store. A linear bound on the growth of the store supplies a space estimate for polynomial-time subroutines.

import Definitions.hex_6c.hex_41.Def_SscStructuredProgram
import Definitions.hex_fb.hex_74.Def_SscStackIO
import Mathlib.Algebra.BigOperators.Fin

namespace Ssc.BitControl

open StackCode
open OAI.Algorithms.SubexponentialSAT
namespace BP
export OAI.Algorithms.SubexponentialSAT.BitProgram (Program Cfg readRegs execInstr step)
end BP

abbrev Control (r l : ℕ) := Option (Fin l) × (Fin r → Bool)

def configuration {r k l : ℕ} (c : BP.Cfg r k l) : Control r l × Banks k := ((c.pc,c.regs),c.stacks)

def table {r k l : ℕ} (P : BP.Program r k l) : StackCode.Program k (Control r l) := fun (pc,regs) =>
  match pc with
  | none => .halt
  | some i =>
    match P.code i with
    | .halt => .jump (none,regs)
    | .goto q => .jump (some q,regs)
    | .set dst b q => .jump (some q,Function.update regs dst b)
    | .copy dst src q => .jump (some q,Function.update regs dst (regs src))
    | .bnot dst src q => .jump (some q,Function.update regs dst (!(regs src)))
    | .band dst a b q => .jump (some q,Function.update regs dst (regs a && regs b))
    | .bor dst a b q => .jump (some q,Function.update regs dst (regs a || regs b))
    | .bxor dst a b q => .jump (some q,Function.update regs dst (regs a ^^ regs b))
    | .branch b yes no => .jump (some (if regs b then yes else no),regs)
    | .push i src q => .access i (.push (regs src) (some q,regs))
    | .peek i val pres q =>
      let next := fun x => (some q,BP.readRegs regs val pres x)
      .access i (.peek (next none) (next (some false)) (next (some true)))
    | .pop i val pres q =>
      let next := fun x => (some q,BP.readRegs regs val pres x)
      .access i (.pop (next none) (next (some false)) (next (some true)))

theorem exactStep {r k l : ℕ} (P : BP.Program r k l) (c : BP.Cfg r k l) :
    exec (table P) (configuration c) = (BP.step P c).map configuration := by
  rcases c with ⟨pc,regs,s⟩
  cases pc with
  | none => rfl
  | some z =>
    change exec (table P) ((some z,regs),s) = some (configuration (BP.execInstr (P.code z) ⟨some z,regs,s⟩))
    cases h : P.code z <;> simp only [exec,table,h,act,BP.execInstr,configuration] <;> try rfl
    all_goals first
      | (rename_i st v p q; cases hl : s st with
          | nil => rfl
          | cons b tail => cases b <;> rfl)
      | (rename_i test yes no; cases hb : regs test <;> simp [hb])

theorem wordSize {k : ℕ} (s : Banks k) : (pack s).length = k+∑ i,(s i).length := by
  simp [pack,packRows,List.map_ofFn,List.sum_ofFn,Finset.sum_add_distrib,Nat.add_comm]

private theorem updatedLength {k : ℕ} (s : Banks k) (i : Fin k) (v : List Bool) :
    (pack (Function.update s i v)).length+(s i).length = (pack s).length+v.length := by
  have map : (fun j => (Function.update s i v j).length)=Function.update (fun j => (s j).length) i v.length := by
    funext j
    by_cases h : j=i <;> simp [h,Function.update_of_ne]
  rw [wordSize,wordSize,map,Finset.sum_update_of_mem (Finset.mem_univ i)]
  rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin k)) (fun j => (s j).length) (Finset.mem_univ i)]
  simp only [Finset.sdiff_singleton_eq_erase]
  omega

theorem growth {k : ℕ} {Q : Type} {P : StackCode.Program k Q} {a b : Q × Banks k} (step : exec P a=some b) :
    (pack b.2).length ≤ (pack a.2).length + 1 := by
  rcases a with ⟨qa,s⟩
  cases h : P qa with
  | halt => simp [exec,h] at step
  | jump q => have eq : (q,s)=b := by simpa [exec,h] using step
              subst b; simp
  | access i op =>
    have eq : act i op s=b := by simpa [exec,h] using step
    subst b
    cases op with
    | push v q =>
      change (pack (Function.update s i (v::s i))).length≤(pack s).length+1
      have h := updatedLength s i (v::s i)
      simp only [List.length_cons] at h
      omega
    | peek => simp [act]
    | pop =>
      change (pack (Function.update s i (s i).tail)).length≤(pack s).length+1
      have h := updatedLength s i (s i).tail
      simp only [List.length_tail] at h
      omega

/-- A polynomial-time subroutine inherits a space bound directly: each stack instruction
adds at most one live tape symbol. For longer computations an independent peak bound can
be supplied at each prefix. -/
theorem traceSpace {r k l B n : ℕ} (P : BP.Program r k l) {a b : BP.Cfg r k l}
    (tr : BitProgram.Trace P n a b)
    (bounded : ∀ i c, i≤n → BitProgram.Trace P i a c → (pack c.stacks).length≤B) :
    Run (table P) B (configuration a) n (configuration b) := by
  induction tr with
  | refl a => exact .stop _ (bounded 0 a (by omega) (.refl _))
  | @cons n a d e h tr ih =>
    have first : exec (table P) (configuration a)=some (configuration d) := by rw [exactStep,h]; rfl
    refine .next (bounded 0 a (by omega) (.refl _)) first (ih ?_)
    intro i c hi trace
    exact bounded (i+1) c (by omega) (.cons h trace)

theorem tracePolynomial {r k l B n : ℕ} (P : BP.Program r k l) {a b : BP.Cfg r k l}
    (tr : BitProgram.Trace P n a b) (bound : (pack a.stacks).length+n≤B) :
    Run (table P) B (configuration a) n (configuration b) := by
  induction tr with
  | refl a => exact .stop _ (by simpa [configuration] using bound)
  | @cons n a d e h tr ih =>
    have first : exec (table P) (configuration a)=some (configuration d) := by rw [exactStep,h]; rfl
    have g := growth first
    change (pack d.stacks).length≤(pack a.stacks).length+1 at g
    exact .next (by dsimp [configuration]; omega) first (ih (by omega))

end Ssc.BitControl


