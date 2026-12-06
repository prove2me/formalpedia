-- Prove2me | Definitions.hex_64.hex_49.Def_SscInverseProgram
-- name    : SscInverseProgram
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:04:11.062654+00:00
-- url     : https://prove2.me/theorems/6449bb24-5bc2-57fa-a620-f26d42e88e71
-- title:
--   The fixed word program for inversion
-- statement:
--   A polynomial-time program computes the residue-field seed, squares it, and applies the requested number of Newton refinements.

import Definitions.hex_78.hex_b6.Def_SscInverseSeed
import Definitions.hex_f0.hex_5b.Def_SscKernelIterations

namespace Ssc.D1.InverseProgram

open WordCode WordCode.Block WordCode.Resources WordRing WordPlan CoefficientProgram KernelIterations

def digits : List Cmd := [.ring .mul 2 2 2,.ring .mul 2 2 1]

def digit {v} (K : Kernel v) := program K digits
theorem guardFree {v} (K : Kernel v) : publicPort v 7∉(digit K).writes := by rw [digit,modified]; decide
def loops {v} (K : Kernel v) := times (publicPort v 7) (digit K) (guardFree K)

def reset : Cmd := .bits BinaryWord.copy 2 0 0
def square : Cmd := .ring .mul 2 2 2

def seed {v} (K : Kernel v) := seq (call K reset) (seq (loops K) (call K square))
def inverse {v} (K : Kernel v) := seq (seed K) (KernelIterations.refine K)

theorem poly {v} (K : Kernel v) : Poly (inverse K) :=
  poly_seq (poly_seq (callPoly _ _) (poly_seq (times_poly _ _ (guardFree K) (WordPlan.polynomial _ _)
    (growth_seq (ringStable _ _ _ _ _) (growth_seq (ringStable _ _ _ _ _) stable_skip))) (callPoly _ _)))
    (KernelIterations.polynomial _)

theorem refineStable {v} (K : Kernel v) : Stable (inverse K) :=
  growth_seq (growth_seq (HornerProgram.bitStable K BinaryWord.copy 2 0 0 (assign_stable _ _))
    (growth_seq (times_stable _ _ _ (growth_seq (ringStable _ _ _ _ _) (growth_seq (ringStable _ _ _ _ _) stable_skip)))
      (ringStable _ _ _ _ _))) (times_stable _ _ _ (KernelIterations.stable K))

private theorem iter {v A} (K : Kernel v) (params : Store v) (ops : RingCode A) (enc : A→List Bool)
    (valid : Implements K params ops enc) (one x y : A) (s : Store (v+32))
    (input : Holds K params enc one x s y) :
    Holds K params enc one x ((loops K).proc.result s) (FrobeniusSeed.accumulate ops x (s (publicPort v 7)).length y) := by
  let fun_ (z : A) := ops.mul (ops.mul z z) x
  have each (t : Store (v+32)) (a : A) (b : Bool) (rest : List Bool) (_ : t (publicPort v 7)=b::rest)
      (h : Holds K params enc one x t a) :
      Holds K params enc one x ((digit K).proc.result (Function.update t (publicPort v 7) rest)) (fun_ a) := by
    let st := Function.update t (publicPort v 7) rest
    let view := st ∘ publicPort v
    have at_ (j : Reg) (neq : j≠7) : view j=t (publicPort v j) := Function.update_of_ne ((publicPort v).injective.ne neq) _ _
    have rep : Represents K params st view := by
      refine ⟨fun _=>rfl,?_⟩
      intro j hj
      change Function.update t (publicPort v 7) rest (internal v j)=_
      rw [Function.update_of_ne (ip j 7)]
      exact h.settings j hj
    have trace : HornerTrace.Reaches ops enc view digits (fun u=>u 2=enc (fun_ a)) := by
      refine HornerTrace.ringOp a a ((at_ 2 (by decide)).trans h.current) ((at_ 2 (by decide)).trans h.current) ?_
      refine HornerTrace.ringOp (ops.mul a a) x (by simp [act]) ?_ ?_
      · exact (Function.update_of_ne (by decide : (1:Reg)≠2) _ _).trans ((at_ 1 (by decide)).trans h.argument)
      · exact HornerTrace.stop (by simp [act,fun_])
    obtain ⟨u,tr,computed⟩ := trace
    have actual := WordPlan.sound K params _ _ valid rep tr
    have same (j : Reg) (neq : j≠2) : (digit K).proc.result st (publicPort v j)=view j :=
      (digit K).frame _ (by simp [digit,modified,digits,dest,neq]) st
    exact ⟨actual.settings,(same 0 (by decide)).trans ((at_ 0 (by decide)).trans h.unitValue),
      (same 1 (by decide)).trans ((at_ 1 (by decide)).trans h.argument),(actual.visible 2).trans computed⟩
  have whole := countedInvariant (publicPort v 7) (digit K) (guardFree K) (Holds K params enc one x) (fun a _=>fun_ a) each s y input
  have count (ws : List Bool) (z : A) : ws.foldl (fun a _=>fun_ a) z=FrobeniusSeed.accumulate ops x ws.length z := by
    have sh (n : ℕ) (a : A) : FrobeniusSeed.accumulate ops x n (fun_ a)=fun_ (FrobeniusSeed.accumulate ops x n a) := by
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg fun_ ih
    induction ws generalizing z with
    | nil => rfl
    | cons b bs ih => exact (ih _).trans (sh _ _)
  simpa only [loops,count] using whole

theorem seedValue {v A} (K : Kernel v) (params : Store v) (ops : RingCode A) (enc : A→List Bool)
    (valid : Implements K params ops enc) (one x : A) (s : Store (v+32))
    (paramsOK : Agrees K.settings (s ∘ internal v) params) (on : s (publicPort v 0)=enc one) (arg : s (publicPort v 1)=enc x) :
    Holds K params enc one x ((seed K).proc.result s) (FrobeniusSeed.seed ops one x (s (publicPort v 7)).length) := by
  let view := s ∘ publicPort v
  have rep : Represents K params s view := ⟨fun _=>rfl,paramsOK⟩
  let t := (call K reset).proc.result s
  have start := runOne K params _ _ valid rep (One.bits BinaryWord.copy 2 0 0)
  have unchanged (j : Reg) (ne_ : j≠2) : t (publicPort v j)=view j := (call K reset).frame _ (by simpa [callWrites,reset,dest] using ne_) s
  have init : Holds K params enc one x t one := ⟨start.settings,(unchanged 0 (by decide)).trans on,
    (unchanged 1 (by decide)).trans arg,(start.visible 2).trans ((Function.update_self ..).trans on)⟩
  have before := iter K params ops enc valid one x one t init
  rw [show t (publicPort v 7)=s (publicPort v 7) from unchanged 7 (by decide)] at before
  let u := (loops K).proc.result t
  let a := FrobeniusSeed.accumulate ops x (s (publicPort v 7)).length one
  have mid : Represents K params u (u ∘ publicPort v) := ⟨fun _=>rfl,before.settings⟩
  have final_ := runOne K params _ _ valid mid (One.ring a a .mul 2 2 2 before.current before.current)
  have kept (j : Reg) (ne_ : j≠2) : (call K square).proc.result u (publicPort v j)=u (publicPort v j) :=
    (call K square).frame _ (by simpa [callWrites,square,dest] using ne_) u
  exact ⟨final_.settings,(kept 0 (by decide)).trans before.unitValue,(kept 1 (by decide)).trans before.argument,
    (final_.visible 2).trans (Function.update_self ..)⟩

theorem run {v A} (K : Kernel v) (params : Store v) (ops : RingCode A) (enc : A→List Bool)
    (valid : Implements K params ops enc) (one x : A) (s : Store (v+32))
    (paramsOK : Agrees K.settings (s ∘ internal v) params) (on : s (publicPort v 0)=enc one) (arg : s (publicPort v 1)=enc x) :
    (inverse K).proc.result s (publicPort v 2)=enc (RingCode.refineInverse ops one x (s (publicPort v 6)).length
      (FrobeniusSeed.seed ops one x (s (publicPort v 7)).length)) := by
  have init := seedValue K params ops enc valid one x s paramsOK on arg
  have h := KernelIterations.correct K params ops enc valid one x _ ((seed K).proc.result s) init
  have keeps : publicPort v 6∉(seed K).writes := by simp (disch := decide) [seed,seq,loops,times,digit,modified,callWrites,digits,reset,square,dest]
  rw [(seed K).frame _ keeps] at h
  exact h

end Ssc.D1.InverseProgram


