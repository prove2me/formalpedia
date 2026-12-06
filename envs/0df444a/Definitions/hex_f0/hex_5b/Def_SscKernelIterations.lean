-- Prove2me | Definitions.hex_f0.hex_5b.Def_SscKernelIterations
-- name    : SscKernelIterations
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:03:53.805206+00:00
-- url     : https://prove2.me/theorems/f05b633e-467f-526e-ab4d-70f53f18a135
-- title:
--   Counted loops for ring operations
-- statement:
--   An invariant links each source step to a counted execution. A fixed ring program performs Newton refinement with a polynomial instruction bound.

import Definitions.hex_5b.hex_6e.Def_SscRingInverse
import Definitions.hex_b3.hex_32.Def_SscWordPlan
import Definitions.hex_7d.hex_d6.Def_SscHornerTrace

namespace Ssc.WordCode.Resources

/-- A logical invariant may include the caller's buffers. At each iteration the counter
has already lost its first bit when the compiled body starts. -/
theorem countedInvariant {v X} (i : Fin v) (body : Block v) (safe : i∉body.writes)
    (holds : Store v→X→Prop) (update : X→Bool→X)
    (one : ∀ s x b rest, s i=b::rest → holds s x →
      holds (body.proc.result (Function.update s i rest)) (update x b))
    (s : Store v) (x : X) (input : holds s x) :
    holds ((Block.times i body safe).proc.result s) ((s i).foldl update x) := by
  generalize hw : s i=word
  induction word generalizing s x with
  | nil =>
    have e := (Proc.repeat_empty i body.proc (body.frame i safe) s hw).1
    change (Block.times i body safe).proc.result s=s at e
    rw [e]; exact input
  | cons b rest ih =>
    let t := body.proc.result (Function.update s i rest)
    have h : (Block.times i body safe).proc.result s=(Block.times i body safe).proc.result t :=
      (Proc.repeat_step i body.proc (body.frame i safe) s b rest hw).1
    have guard_ : t i=rest := (body.frame _ safe _).trans (Function.update_self ..)
    rw [h]
    exact ih t _ (one s x b rest hw input) guard_

end Ssc.WordCode.Resources

namespace Ssc.D1.KernelIterations

open WordCode WordCode.Block WordCode.Resources WordRing WordPlan CoefficientProgram

theorem ringStable {v} (K : Kernel v) (op : Op) (z x y : Reg) : Stable (call K (.ring op z x y)) :=
  growth_seq (assign_stable _ _) (growth_seq (assign_stable _ _)
    (growth_seq (Allocation.growth _ (K.space op)) (growth_seq (assign_stable _ _) stable_skip)))

def commands : List Cmd := [.ring .add 3 0 0, .ring .mul 4 1 2, .ring .sub 5 3 4, .ring .mul 2 2 5]

def body {v} (K : Kernel v) := program K commands

theorem safe {v} (K : Kernel v) : publicPort v 6∉(body K).writes := by rw [body,modified]; decide

def refine {v} (K : Kernel v) := times (publicPort v 6) (body K) (safe K)

theorem stable {v} (K : Kernel v) : Stable (body K) := growth_seq (ringStable _ _ _ _ _)
  (growth_seq (ringStable _ _ _ _ _) (growth_seq (ringStable _ _ _ _ _) (growth_seq (ringStable _ _ _ _ _) stable_skip)))

theorem polynomial {v} (K : Kernel v) : Poly (refine K) := times_poly _ _ (safe K) (WordPlan.polynomial _ _) (stable K)

theorem trace {A} (ops : RingCode A) (enc : A→List Bool) (one x y : A) (s : View)
    (on : s 0=enc one) (valx : s 1=enc x) (valy : s 2=enc y) :
    HornerTrace.Reaches ops enc s commands (fun t=>t 2=enc (ops.mul y (ops.sub (ops.add one one) (ops.mul x y)))) := by
  unfold commands
  refine HornerTrace.ringOp one one on on ?_
  refine HornerTrace.ringOp x y ?_ ?_ ?_ <;> try (solve | simp (disch := decide) [Function.update_of_ne,valx,valy])
  refine HornerTrace.ringOp (ops.add one one) (ops.mul x y) ?_ ?_ ?_
  · simp (disch := decide) [Function.update_of_ne,act]
  · simp [act]
  refine HornerTrace.ringOp y (ops.sub (ops.add one one) (ops.mul x y)) ?_ ?_ ?_
  · simp (disch := decide) [Function.update_of_ne,valy]
  · simp [act]
  exact HornerTrace.stop (by simp [act])

structure Holds {v A} (K : Kernel v) (params : Store v) (enc : A→List Bool) (one x : A)
    (s : Store (v+32)) (y : A) : Prop where
  settings : Agrees K.settings (s ∘ internal v) params
  unitValue : s (publicPort v 0)=enc one
  argument : s (publicPort v 1)=enc x
  current : s (publicPort v 2)=enc y

theorem correct {v A} (K : Kernel v) (params : Store v) (ops : RingCode A) (enc : A→List Bool)
    (valid : Implements K params ops enc) (one x y : A) (s : Store (v+32))
    (setup : Holds K params enc one x s y) :
    (refine K).proc.result s (publicPort v 2)=enc (RingCode.refineInverse ops one x (s (publicPort v 6)).length y) := by
  let u : A→A := fun z=>ops.mul z (ops.sub (ops.add one one) (ops.mul x z))
  have apply_ (t : Store (v+32)) (a : A) (b : Bool) (rest : List Bool) (_ : t (publicPort v 6)=b::rest)
      (init : Holds K params enc one x t a) :
      Holds K params enc one x ((body K).proc.result (Function.update t (publicPort v 6) rest)) (u a) := by
    let st := Function.update t (publicPort v 6) rest
    let view := st ∘ publicPort v
    have same (j : Reg) (h : j≠6) : view j=t (publicPort v j) := Function.update_of_ne ((publicPort v).injective.ne h) _ _
    have before : Represents K params st view := by
      refine ⟨fun _=>rfl,?_⟩
      intro j hj
      change Function.update t (publicPort v 6) rest (internal v j)=_
      rw [Function.update_of_ne (ip j 6)]
      exact init.settings j hj
    obtain ⟨done_,tr,computed⟩ := trace ops enc one x a view ((same 0 (by decide)).trans init.unitValue)
      ((same 1 (by decide)).trans init.argument) ((same 2 (by decide)).trans init.current)
    have real := WordPlan.sound K params _ _ valid before tr
    have preserves (j : Reg) (h : j=0 ∨ j=1) : (body K).proc.result st (publicPort v j)=view j :=
      (body K).frame _ (by rw [body,modified]; rcases h with rfl|rfl <;> decide) st
    exact ⟨real.settings,(preserves 0 (Or.inl rfl)).trans ((same 0 (by decide)).trans init.unitValue),
      (preserves 1 (Or.inr rfl)).trans ((same 1 (by decide)).trans init.argument),(real.visible 2).trans computed⟩
  have run_ := countedInvariant (publicPort v 6) (body K) (safe K) (Holds K params enc one x) (fun a _=>u a) apply_ s y setup
  have count (ws : List Bool) (z : A) : ws.foldl (fun a _=>u a) z=RingCode.refineInverse ops one x ws.length z := by
    have shift (n : ℕ) (a : A) : RingCode.refineInverse ops one x n (u a)=u (RingCode.refineInverse ops one x n a) := by
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg u ih
    induction ws generalizing z with
    | nil => rfl
    | cons b bs ih => exact (ih (u z)).trans (shift _ _)
  exact run_.current.trans (congrArg enc (count _ _))

end Ssc.D1.KernelIterations


