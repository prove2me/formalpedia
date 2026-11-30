-- Prove2me | solution 1 for AnonymousDirectedCounting.Exact.core_polynomial_implementation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:57:35.248209+00:00
-- url     : https://prove2.me/submissions/34888985-1bb2-43a3-877f-f1e71dea0a8a

import Mathlib
import Definitions.hex_31.hex_17.Def_ADDN_A12_057
import Definitions.hex_b3.hex_23.Def_AnonymousDirectedCounting_Exact_LocalCost
import Definitions.hex_a7.hex_c4.Def_AnonymousDirectedCounting_Exact_Protocols
import Theorems.hex_e2.hex_b2.Thm_AnonymousDirectedCounting_Exact_core_upper_bound
import Theorems.hex_0c.hex_5f.Thm_AnonymousDirectedCounting_Exact_sharp_upper_bound

set_option autoImplicit false

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace ADCConv
open Counting Counting.StackMachine Counting.StackMachine.Routine Counting.StackMachine.EncodingPrograms
abbrev skipR (reg : Nat) : Routine reg := ⟨0,fun _ => .halt⟩
theorem skipR_executes {reg : Nat} (store : Store reg) : Executes (skipR reg) store 0 store :=
  ⟨⟨0,store⟩,rfl,rfl,rfl⟩
abbrev pushR {reg : Nat} (target : Fin (reg+2)) (bit : Bool) : Routine reg :=
  ⟨1,fun control => if control = 0 then .push target bit 1 else .halt⟩
theorem pushR_executes {reg : Nat} (target : Fin (reg+2)) (bit : Bool) (store : Store reg) :
    Executes (pushR target bit) store 1 (Function.update store target (bit::store target)) := by
  refine ⟨⟨1,Function.update store target (bit::store target)⟩,?_,?_,rfl⟩
  · simp [Machine.run,step,pushR]
  · simp [step,pushR]
def prependR {reg : Nat} (target : Fin (reg+2)) : List Bool → Routine reg
  | [] => skipR reg
  | bit::rest => sequence (prependR target rest) (pushR target bit)
theorem prependR_executes {reg : Nat} (target : Fin (reg+2)) (word : List Bool) (store : Store reg) :
    Executes (prependR target word) store (2*word.length) (Function.update store target (word++store target)) := by
  induction word generalizing store with
  | nil => simpa only [prependR,List.length_nil,Nat.mul_zero,List.nil_append,Function.update_eq_self] using skipR_executes store
  | cons bit rest ih =>
      have combined := (ih store).sequence (pushR_executes target bit (Function.update store target (rest++store target)))
      simpa only [prependR,List.length_cons,List.cons_append,Function.update_self,Function.update_idem,
        show 2*(rest.length+1) = 2*rest.length+1+1 by omega] using combined
def popR {reg : Nat} (source : Fin (reg+2)) : Routine reg := branchRoutine source (skipR reg) (skipR reg)
theorem popR_executes {reg : Nat} (source : Fin (reg+2)) (store : Store reg) (bit : Bool) (rest : List Bool)
    (h : store source = bit::rest) :
    Executes (popR source) store 1 (Function.update store source rest) := by
  cases bit
  · exact branch_executes_false source _ _ store _ rest 0 h (skipR_executes _)
  · exact branch_executes_true source _ _ store _ rest 0 h (skipR_executes _)
abbrev revR {reg : Nat} (source target : Fin (reg+2)) : Routine reg :=
  Routine.ofProgram (ListPrograms.reverseProgram reg source target)
theorem revR_executes {reg : Nat} (source target : Fin (reg+2)) (distinct : source ≠ target)
    (store : Store reg) :
    Executes (revR source target) store (2*(store source).length+1)
      (Function.update (Function.update store source []) target ((store source).reverse++store target)) := by
  refine ⟨ListPrograms.reverseConfig reg source target 3 store [] ((store source).reverse++store target),
    ?_, ListPrograms.reverse_halted _ _ _ _ _ _, ?_⟩
  · have start : (⟨0,store⟩ : Config (ListPrograms.reverseProgram reg source target)) =
        ListPrograms.reverseConfig reg source target 0 store (store source) (store target) := by
      apply congrArg (Config.mk _)
      show store = fun r => if r=source then store source else if r=target then store target else store r
      funext r
      split_ifs with a b
      · subst a; rfl
      · subst b; rfl
      · rfl
    change Machine.run (step (ListPrograms.reverseProgram reg source target)) _ ⟨0,store⟩ = _
    rw [start]
    exact ListPrograms.reverse_run reg source target distinct store (store source) (store target)
  · funext r
    simp only [ListPrograms.reverseConfig, Function.update_apply]
    split_ifs with a b c <;> simp_all
def whileTrue {reg : Nat} (counter : Fin (reg+2)) (body : Routine reg) : Routine reg where
  states := body.states+2
  code control :=
    if control.val = 0 then .pop counter 1 1 (loopControl body 0)
    else if control.val = 1 then .halt
    else match body.code ⟨control.val-2,by have := control.isLt; omega⟩ with
      | .halt => .jump 0
      | instruction => instruction.relabel (loopControl body)
def wConfig {reg : Nat} (counter : Fin (reg+2)) (body : Routine reg)
    (config : Config body.program) : Config (whileTrue counter body).program :=
  ⟨loopControl body config.control,config.store⟩
theorem w_body_code {reg : Nat} (counter : Fin (reg+2)) (body : Routine reg)
    (control : Control body.program) :
    (whileTrue counter body).code (loopControl body control) =
      match body.code control with
      | .halt => .jump 0
      | instruction => instruction.relabel (loopControl body) := by
  have notZero : ¬control.val+2 = 0 := by omega
  have notOne : ¬control.val+2 = 1 := by omega
  simp only [whileTrue,loopControl,notZero,notOne,if_false,Nat.add_sub_cancel]
  try rfl
theorem w_step {reg : Nat} (counter : Fin (reg+2)) (body : Routine reg)
    (config next : Config body.program) (success : step body.program config = some next) :
    step (whileTrue counter body).program (wConfig counter body config) = some (wConfig counter body next) := by
  unfold step at success ⊢
  dsimp only [wConfig,program] at success ⊢
  rw [w_body_code]
  cases instruction : body.code config.control with
  | halt => simp [instruction] at success
  | jump target =>
      simp only [instruction,Option.some.injEq] at success
      subst next
      rfl
  | push register bit target =>
      simp only [instruction,Option.some.injEq] at success
      subst next
      rfl
  | pop register empty zero one =>
      cases contents : config.store register with
      | nil =>
          simp only [instruction,contents,Option.some.injEq] at success
          subst next
          simp only [Instruction.relabel,contents]
      | cons bit rest =>
          simp only [instruction,contents,Option.some.injEq] at success
          subst next
          cases bit <;> simp only [Instruction.relabel,contents,ite_true,Bool.false_eq_true,if_false]
theorem w_halt {reg : Nat} (counter : Fin (reg+2)) (body : Routine reg)
    (config : Config body.program) (halted : step body.program config = none) :
    step (whileTrue counter body).program (wConfig counter body config) =
      some ⟨0,config.store⟩ := by
  have stop : body.code config.control = .halt := by
    cases instruction : body.code config.control <;> simp_all [step,program]
    split at halted <;> contradiction
  unfold step
  dsimp only [wConfig,program]
  rw [w_body_code,stop]
theorem w_run {reg : Nat} (counter : Fin (reg+2)) (body : Routine reg) (steps : Nat)
    {start finish : Config body.program} (success : Machine.run (step body.program) steps start = some finish) :
    Machine.run (step (whileTrue counter body).program) steps (wConfig counter body start) =
      some (wConfig counter body finish) := by
  induction steps generalizing start with
  | zero => have equal := Option.some.inj success; subst finish; rfl
  | succ steps ih =>
      cases next : step body.program start with
      | none => simp only [Machine.run,next,Option.bind_none] at success; contradiction
      | some middle =>
          have tail : Machine.run (step body.program) steps middle = some finish := by
            simpa only [Machine.run,next,Option.bind_some] using success
          rw [Machine.run,w_step counter body start middle next,Option.bind_some]
          exact ih tail
theorem whileTrue_false {reg : Nat} (counter : Fin (reg+2)) (body : Routine reg)
    (store : Store reg) (rest : List Bool) (contents : store counter = false::rest) :
    Executes (whileTrue counter body) store 1 (Function.update store counter rest) := by
  refine ⟨⟨1,Function.update store counter rest⟩,?_,?_,rfl⟩
  · simp [Machine.run,step,program,whileTrue,contents]
    try rfl
  · simp [step,program,whileTrue]
theorem whileTrue_empty {reg : Nat} (counter : Fin (reg+2)) (body : Routine reg)
    (store : Store reg) (contents : store counter = []) :
    Executes (whileTrue counter body) store 1 store := by
  refine ⟨⟨1,store⟩,?_,?_,rfl⟩
  · simp [Machine.run,step,program,whileTrue,contents]
    try rfl
  · simp [step,program,whileTrue]
theorem whileTrue_true {reg : Nat} (counter : Fin (reg+2)) (body : Routine reg)
    (store middle result : Store reg) (rest : List Bool) (contents : store counter = true::rest)
    (t1 t2 : Nat) (first : Executes body (Function.update store counter rest) t1 middle)
    (again : Executes (whileTrue counter body) middle t2 result) :
    Executes (whileTrue counter body) store (t1+2+t2) result := by
  obtain ⟨finish,executed,halted,output⟩ := first
  obtain ⟨final,ran,stop,out⟩ := again
  refine ⟨final,?_,stop,out⟩
  have firstStep : step (whileTrue counter body).program (⟨0,store⟩ : Config (whileTrue counter body).program) =
      some (wConfig counter body ⟨0,Function.update store counter rest⟩) := by
    simp [step,program,whileTrue,contents,wConfig]
  rw [show t1+2+t2 = ((t1+1)+1)+t2 by omega, Machine.run_add, Machine.run_add, Machine.run, firstStep,
    Option.bind_some, w_run counter body t1 executed, Option.bind_some, Machine.run,
    w_halt counter body finish halted, Option.bind_some]
  change Machine.run (step (whileTrue counter body).program) 0 ⟨0,finish.store⟩ >>= _ = _
  rw [output]
  exact ran
def Within {reg : Nat} (routine : Routine reg) (initial : Store reg) (bound : Nat) (result : Store reg) : Prop :=
  ∃ t ≤ bound, Executes routine initial t result
theorem within_of {reg : Nat} {routine : Routine reg} {initial result : Store reg} {t bound : Nat}
    (h : Executes routine initial t result) (le : t ≤ bound) : Within routine initial bound result :=
  ⟨t,le,h⟩
theorem Within.seq {reg : Nat} {first second : Routine reg} {initial middle result : Store reg} {b1 b2 : Nat}
    (h1 : Within first initial b1 middle) (h2 : Within second middle b2 result) :
    Within (sequence first second) initial (b1+1+b2) result := by
  obtain ⟨t1,le1,e1⟩ := h1
  obtain ⟨t2,le2,e2⟩ := h2
  exact ⟨t1+1+t2,by omega,e1.sequence e2⟩
theorem Within.mono {reg : Nat} {routine : Routine reg} {initial result : Store reg} {b b' : Nat}
    (h : Within routine initial b result) (le : b ≤ b') : Within routine initial b' result := by
  obtain ⟨t,lt,e⟩ := h
  exact ⟨t,by omega,e⟩
def ft {reg : Nat} (source out : Fin (reg+2)) (g : Bool → List Bool) : Routine reg :=
  whileTrue source (branchRoutine source (prependR out (g true).reverse) (prependR out (g false).reverse))
def ftE {reg : Nat} (source out : Fin (reg+2)) (g : Bool → List Bool) (e : List Bool) : Routine reg :=
  sequence (ft source out g) (prependR out e.reverse)
theorem ft_within {reg : Nat} (source out : Fin (reg+2)) (distinct : source ≠ out) (g : Bool → List Bool)
    (gle : ∀ b, (g b).length ≤ 4) (p suffix : List Bool) (store : Store reg)
    (contents : store source = Counting.Encoding.frame p ++ suffix) :
    Within (ft source out g) store (11*p.length+1)
      (Function.update (Function.update store source suffix) out ((p.flatMap g).reverse ++ store out)) := by
  induction p generalizing store with
  | nil =>
    have h := whileTrue_false source (branchRoutine source (prependR out (g true).reverse)
      (prependR out (g false).reverse)) store suffix contents
    have : Function.update (Function.update store source suffix) out ((([] : List Bool).flatMap g).reverse ++ store out) =
        Function.update store source suffix := by
      funext r
      simp only [List.flatMap_nil, List.reverse_nil, List.nil_append, Function.update_apply]
      split_ifs with a b <;> simp_all
    rw [this]
    exact within_of h (by simp)
  | cons b p ih =>
    have c1 : store source = true :: (b :: (Counting.Encoding.frame p ++ suffix)) := by
      rw [contents]; rfl
    set s1 := Function.update store source (b :: (Counting.Encoding.frame p ++ suffix)) with hs1
    set s2 := Function.update (Function.update s1 source (Counting.Encoding.frame p ++ suffix)) out
      ((g b).reverse ++ s1 out) with hs2
    have body : Executes (branchRoutine source (prependR out (g true).reverse) (prependR out (g false).reverse))
        s1 (1+2*(g b).length) s2 := by
      have pre := prependR_executes out (g b).reverse (Function.update s1 source (Counting.Encoding.frame p ++ suffix))
      have eq1 : (Function.update s1 source (Counting.Encoding.frame p ++ suffix)) out = s1 out := by
        simp [Function.update_apply, Ne.symm distinct]
      rw [eq1, List.length_reverse] at pre
      have s1src : s1 source = b :: (Counting.Encoding.frame p ++ suffix) := by simp [hs1]
      cases b
      · exact branch_executes_false source _ _ s1 s2 _ _ s1src pre
      · exact branch_executes_true source _ _ s1 s2 _ _ s1src pre
    have s2src : s2 source = Counting.Encoding.frame p ++ suffix := by
      simp [hs2, distinct]
    obtain ⟨t2,le2,rest⟩ := ih s2 s2src
    have heq : Function.update (Function.update s2 source suffix) out ((p.flatMap g).reverse ++ s2 out) =
        Function.update (Function.update store source suffix) out (((b::p).flatMap g).reverse ++ store out) := by
      funext r
      simp only [hs2, hs1, Function.update_apply, List.flatMap_cons, List.reverse_append, List.append_assoc]
      split_ifs with a c <;> simp_all
    rw [heq] at rest
    refine ⟨(1+2*(g b).length)+2+t2,?_,whileTrue_true source _ store s2 _ _ c1 _ _ body rest⟩
    have := gle b
    simp only [List.length_cons]
    omega
theorem ftE_within {reg : Nat} (source out : Fin (reg+2)) (distinct : source ≠ out) (g : Bool → List Bool)
    (gle : ∀ b, (g b).length ≤ 4) (e p suffix : List Bool) (store : Store reg)
    (contents : store source = Counting.Encoding.frame p ++ suffix) :
    Within (ftE source out g e) store (11*p.length+2+2*e.length)
      (Function.update (Function.update store source suffix) out ((p.flatMap g ++ e).reverse ++ store out)) := by
  have h1 := ft_within source out distinct g gle p suffix store contents
  have h2 := prependR_executes out e.reverse
    (Function.update (Function.update store source suffix) out ((p.flatMap g).reverse ++ store out))
  have heq : Function.update (Function.update (Function.update store source suffix) out ((p.flatMap g).reverse ++ store out)) out
      (e.reverse ++ (Function.update (Function.update store source suffix) out ((p.flatMap g).reverse ++ store out)) out) =
      Function.update (Function.update store source suffix) out ((p.flatMap g ++ e).reverse ++ store out) := by
    simp [List.reverse_append]
  rw [heq, List.length_reverse] at h2
  exact (h1.seq (within_of h2 le_rfl)).mono (by omega)
end ADCConv
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace ADCConv
open Counting Counting.StackMachine Counting.StackMachine.Routine Counting.StackMachine.EncodingPrograms
def st (i : Fin 256) (a b c : List Bool) : Store 254 :=
  fun r => if r = i then a else if r = 2 then b else if r = 3 then c else []
section
variable (i : Fin 256) (h2 : i ≠ 2) (h3 : i ≠ 3)
include h2 h3
theorem st_i (a b c : List Bool) : st i a b c i = a := by simp [st]
theorem st_2 (a b c : List Bool) : st i a b c 2 = b := by simp [st, Ne.symm h2]
theorem st_3 (a b c : List Bool) : st i a b c 3 = c := by simp [st, Ne.symm h3]
theorem upd_i (a b c a' : List Bool) : Function.update (st i a b c) i a' = st i a' b c := by
  funext r; by_cases h : r = i
  · subst h; simp [st]
  · simp [st, h, Function.update_apply]
theorem upd_2 (a b c b' : List Bool) : Function.update (st i a b c) 2 b' = st i a b' c := by
  funext r; by_cases h : r = 2
  · subst h; simp [st, Ne.symm h2]
  · simp [st, h, Function.update_apply]
theorem upd_3 (a b c c' : List Bool) : Function.update (st i a b c) 3 c' = st i a b c' := by
  funext r; by_cases h : r = 3
  · subst h; simp [st, Ne.symm h3]
  · simp [st, h, Function.update_apply]
theorem st_pre2 (w a b c : List Bool) : Within (prependR 2 w) (st i a b c) (2*w.length) (st i a (w ++ b) c) := by
  have h := prependR_executes (2 : Fin 256) w (st i a b c)
  rw [st_2 i h2 h3, upd_2 i h2 h3] at h
  exact within_of h le_rfl
theorem st_pop (x : Bool) (a b c : List Bool) : Within (popR i) (st i (x::a) b c) 1 (st i a b c) := by
  have h := popR_executes i (st i (x::a) b c) x a (st_i i h2 h3 _ _ _)
  rw [upd_i i h2 h3] at h
  exact within_of h le_rfl
theorem st_ftE2 (g : Bool → List Bool) (gle : ∀ b, (g b).length ≤ 4) (e p a b c : List Bool) :
    Within (ftE i 2 g e) (st i (Encoding.frame p ++ a) b c) (11*p.length+2+2*e.length)
      (st i a ((p.flatMap g ++ e).reverse ++ b) c) := by
  have h := ftE_within i 2 h2 g gle e p a (st i (Encoding.frame p ++ a) b c) (st_i i h2 h3 _ _ _)
  rwa [st_2 i h2 h3, upd_i i h2 h3, upd_2 i h2 h3] at h
theorem st_ftE3 (g : Bool → List Bool) (gle : ∀ b, (g b).length ≤ 4) (e p a b c : List Bool) :
    Within (ftE i 3 g e) (st i (Encoding.frame p ++ a) b c) (11*p.length+2+2*e.length)
      (st i a b ((p.flatMap g ++ e).reverse ++ c)) := by
  have h := ftE_within i 3 h3 g gle e p a (st i (Encoding.frame p ++ a) b c) (st_i i h2 h3 _ _ _)
  rwa [st_3 i h2 h3, upd_i i h2 h3, upd_3 i h2 h3] at h
theorem st_rev3 (a b c : List Bool) : Within (revR 3 i) (st i a b c) (2*c.length+1) (st i (c.reverse ++ a) b []) := by
  have h := revR_executes (3 : Fin 256) i (Ne.symm h3) (st i a b c)
  rw [st_3 i h2 h3, upd_3 i h2 h3, st_i i h2 h3, upd_i i h2 h3] at h
  exact within_of h le_rfl
theorem st_rev2 (a b c : List Bool) : Within (revR 2 i) (st i a b c) (2*b.length+1) (st i (b.reverse ++ a) [] c) := by
  have h := revR_executes (2 : Fin 256) i (Ne.symm h2) (st i a b c)
  rw [st_2 i h2 h3, upd_2 i h2 h3, st_i i h2 h3, upd_i i h2 h3] at h
  exact within_of h le_rfl
end
def cp (b : Bool) : List Bool := [true, b]
def w3 (b : Bool) : List Bool := [true, true, true, b]
def one (b : Bool) : List Bool := [b]
def none0 (_ : Bool) : List Bool := []
theorem cp_le (b : Bool) : (cp b).length ≤ 4 := by simp [cp]
theorem w3_le (b : Bool) : (w3 b).length ≤ 4 := by simp [w3]
theorem one_le (b : Bool) : (one b).length ≤ 4 := by simp [one]
theorem none0_le (b : Bool) : (none0 b).length ≤ 4 := by simp [none0]
theorem len_cp (p : List Bool) : (p.flatMap cp).length = 2*p.length := by
  induction p with
  | nil => rfl
  | cons b p ih => simp [List.flatMap_cons, cp, ih]; omega
theorem len_w3 (p : List Bool) : (p.flatMap w3).length = 4*p.length := by
  induction p with
  | nil => rfl
  | cons b p ih => simp [List.flatMap_cons, w3, ih]; omega
theorem flat_one (p : List Bool) : p.flatMap one = p := by
  induction p with
  | nil => rfl
  | cons b p ih => simp [List.flatMap_cons, one, ih]
theorem flat_none0 (p : List Bool) : p.flatMap none0 = [] := by
  induction p with
  | nil => rfl
  | cons b p ih => simp [List.flatMap_cons, none0]
theorem frame_eq (p : List Bool) : Encoding.frame p = p.flatMap cp ++ [false] := by
  induction p with
  | nil => rfl
  | cons b p ih => simp [Encoding.frame, List.flatMap_cons, cp, ih]
theorem frame_cp (p : List Bool) : (Encoding.frame p).flatMap cp = p.flatMap w3 ++ [true, false] := by
  induction p with
  | nil => rfl
  | cons b p ih => simp [Encoding.frame, List.flatMap_cons, cp, w3, ih]
def mIn (q : List Bool × List Bool) : List Bool := true :: true :: (Encoding.frame q.1 ++ Encoding.frame q.2)
def mOut (q : List Bool × List Bool) : List Bool := q.1.flatMap cp ++ (q.2.flatMap w3 ++ [true, false])
def msgBody : Routine 254 :=
  sequence (popR 0) (sequence (ftE 0 2 cp []) (ftE 0 2 w3 [true, false]))
def msgLoop : Routine 254 := whileTrue 0 msgBody
theorem len_mOut (qs : List (List Bool × List Bool)) :
    (qs.flatMap mOut).length ≤ 2 * (qs.flatMap mIn).length := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append]
    have : (mOut q).length ≤ 2*(mIn q).length := by
      simp only [mOut, mIn, List.length_append, len_cp, len_w3, Encoding.frame_length, List.length_cons, List.length_nil]; omega
    omega
theorem msgLoop_within (qs : List (List Bool × List Bool)) (b c : List Bool) :
    Within (whileTrue 0 msgBody) (st 0 (qs.flatMap mIn) b c) (12*(qs.flatMap mIn).length+1)
      (st 0 [] ((qs.flatMap mOut).reverse ++ b) c) := by
  have h2 : (0 : Fin 256) ≠ 2 := by decide
  have h3 : (0 : Fin 256) ≠ 3 := by decide
  induction qs generalizing b with
  | nil =>
    have h := whileTrue_empty (0 : Fin 256) msgBody (st 0 [] b c) (st_i 0 h2 h3 _ _ _)
    simpa using within_of h (le_refl 1)
  | cons q qs ih =>
    obtain ⟨e, cb⟩ := q
    have body : Within msgBody (st 0 (true :: (Encoding.frame e ++ (Encoding.frame cb ++ qs.flatMap mIn))) b c)
        (1+1+((11*e.length+2+2*0)+1+(11*cb.length+2+2*2)))
        (st 0 (qs.flatMap mIn) ((cb.flatMap w3 ++ [true,false]).reverse ++ ((e.flatMap cp ++ []).reverse ++ b)) c) :=
      (st_pop 0 h2 h3 true _ b c).seq ((st_ftE2 0 h2 h3 cp cp_le [] e _ b c).seq
        (st_ftE2 0 h2 h3 w3 w3_le [true,false] cb _ _ c))
    obtain ⟨t1, le1, e1⟩ := body
    obtain ⟨t2, le2, e2⟩ := ih ((cb.flatMap w3 ++ [true,false]).reverse ++ ((e.flatMap cp ++ []).reverse ++ b))
    have start : st 0 (((e, cb) :: qs).flatMap mIn) b c 0 =
        true :: (true :: (Encoding.frame e ++ (Encoding.frame cb ++ qs.flatMap mIn))) := by
      simp [st, mIn]
    have e1' : Executes msgBody (Function.update (st 0 (((e, cb) :: qs).flatMap mIn) b c) 0
        (true :: (Encoding.frame e ++ (Encoding.frame cb ++ qs.flatMap mIn)))) t1
        (st 0 (qs.flatMap mIn) ((cb.flatMap w3 ++ [true,false]).reverse ++ ((e.flatMap cp ++ []).reverse ++ b)) c) := by
      rw [upd_i 0 h2 h3]; exact e1
    have whole := whileTrue_true (0 : Fin 256) msgBody _ _ _ _ start t1 t2 e1' e2
    refine ⟨t1+2+t2, ?_, ?_⟩
    · simp only [List.flatMap_cons, mIn, List.length_append, List.length_cons, Encoding.frame_length] at le2 ⊢
      omega
    · have eq : (qs.flatMap mOut).reverse ++ ((cb.flatMap w3 ++ [true,false]).reverse ++ ((e.flatMap cp ++ []).reverse ++ b)) =
          (((e, cb) :: qs).flatMap mOut).reverse ++ b := by
        simp [List.flatMap_cons, mOut, List.reverse_append, List.append_assoc]
      rw [eq] at whole
      exact whole
end ADCConv
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace ADCConv
open Counting Counting.StackMachine Counting.StackMachine.Routine Counting.StackMachine.EncodingPrograms
open Counting.Executable
theorem encodeBits_eq (w : List Bool) : AnonymousDirectedCounting.Exact.encodeBits w = Encoding.frame w := by
  rw [frame_eq]; rfl
theorem encodeNat_eq (n : ℕ) : AnonymousDirectedCounting.Exact.encodeNat n = Encoding.natural.encode n := by
  simp only [AnonymousDirectedCounting.Exact.encodeNat, encodeBits_eq]; rfl
theorem nat_enc (n : ℕ) : Encoding.natural.encode n = Encoding.frame n.bits := rfl
theorem Within.congr_res {reg : Nat} {r : Routine reg} {s x y : Store reg} {b : Nat}
    (h : Within r s b x) (e : x = y) : Within r s b y := e ▸ h
def qsOf (msgs : List (Vista × ℕ)) : List (List Bool × List Bool) :=
  msgs.map (fun m => (Encoding.vista.encode m.1, m.2.bits))
theorem ourIn_flat (msgs : List (Vista × ℕ)) :
    (msgs.map (fun m => (true :: Encoding.vista.encode m.1, m.2))).flatMap
      (fun p => AnonymousDirectedCounting.Exact.encodeBits p.1 ++ AnonymousDirectedCounting.Exact.encodeNat p.2) =
      (qsOf msgs).flatMap mIn := by
  induction msgs with
  | nil => rfl
  | cons m msgs ih =>
    simp only [List.map_cons, List.flatMap_cons, qsOf] at ih ⊢
    rw [ih, encodeBits_eq, encodeNat_eq]
    simp [Encoding.frame, mIn, Encoding.natural]
theorem ourIn_eq (ell : ℕ) (v : List Bool) (msgs : List (Vista × ℕ)) (d : ℕ) :
    AnonymousDirectedCounting.Exact.localInput ell (true :: v) d
      (msgs.map (fun m => (true :: Encoding.vista.encode m.1, m.2))) =
    Encoding.frame ell.bits ++ (true :: true :: (Encoding.frame v ++ (Encoding.frame d.bits ++
      (Encoding.frame msgs.length.bits ++ (qsOf msgs).flatMap mIn)))) := by
  simp only [AnonymousDirectedCounting.Exact.localInput, ourIn_flat, List.length_map]
  simp only [AnonymousDirectedCounting.Exact.encodeNat, encodeBits_eq, List.append_assoc]
  simp [Encoding.frame]
theorem seq_cp (msgs : List (Vista × ℕ)) :
    (Encoding.sequence (Encoding.product Encoding.vista Encoding.natural) msgs).flatMap cp =
      (qsOf msgs).flatMap mOut := by
  induction msgs with
  | nil => rfl
  | cons m msgs ih =>
    have e1 : Encoding.sequence (Encoding.product Encoding.vista Encoding.natural) (m :: msgs) =
        (Encoding.vista.encode m.1 ++ Encoding.frame m.2.bits) ++
          Encoding.sequence (Encoding.product Encoding.vista Encoding.natural) msgs := rfl
    rw [e1, List.flatMap_append, List.flatMap_append, frame_cp, ih]
    simp [qsOf, mOut, List.append_assoc]
theorem theirIn_eq (ell : ℕ) (D : Vista) (msgs : List (Vista × ℕ)) (d : ℕ) :
    Encoding.frame [false] ++ Encoding.natural.encode ell ++ Encoding.frame (Encoding.vista.encode D) ++
      Encoding.frame ((Encoding.list (Encoding.product Encoding.vista Encoding.natural)).encode msgs) ++
      Encoding.natural.encode d =
    [true, false, false] ++ (ell.bits.flatMap cp ++ [false]) ++ ((Encoding.vista.encode D).flatMap cp ++ [false]) ++
      (msgs.length.bits.flatMap w3 ++ [true, false]) ++ (qsOf msgs).flatMap mOut ++ [false] ++
      (d.bits.flatMap cp ++ [false]) := by
  rw [frame_eq ((Encoding.list (Encoding.product Encoding.vista Encoding.natural)).encode msgs)]
  simp only [Encoding.list, nat_enc, List.flatMap_append, frame_cp, seq_cp]
  simp only [frame_eq, List.append_assoc]
  simp [cp]
def convInR : Routine 254 :=
  sequence (prependR 2 [false, false, true]) <|
  sequence (ftE 0 2 cp [false]) <|
  sequence (popR 0) <|
  sequence (popR 0) <|
  sequence (ftE 0 2 cp [false]) <|
  sequence (ftE 0 3 cp [false]) <|
  sequence (ftE 0 2 w3 [true, false]) <|
  sequence (whileTrue 0 msgBody) <|
  sequence (prependR 2 [false]) <|
  sequence (revR 3 0) (revR 2 0)
theorem convIn_within (a v dd ll : List Bool) (qs : List (List Bool × List Bool)) :
    ∃ B ≤ 40 * ((Encoding.frame a ++ (true :: true :: (Encoding.frame v ++ (Encoding.frame dd ++
        (Encoding.frame ll ++ qs.flatMap mIn))))).length + 1),
      Within convInR (st 0 (Encoding.frame a ++ (true :: true :: (Encoding.frame v ++ (Encoding.frame dd ++
        (Encoding.frame ll ++ qs.flatMap mIn))))) [] []) B
        (st 0 ([true, false, false] ++ (a.flatMap cp ++ [false]) ++ (v.flatMap cp ++ [false]) ++
          (ll.flatMap w3 ++ [true, false]) ++ qs.flatMap mOut ++ [false] ++ (dd.flatMap cp ++ [false])) [] []) := by
  have h2 : (0 : Fin 256) ≠ 2 := by decide
  have h3 : (0 : Fin 256) ≠ 3 := by decide
  have h := (st_pre2 0 h2 h3 [false, false, true] _ [] []).seq <|
    (st_ftE2 0 h2 h3 cp cp_le [false] a _ _ []).seq <|
    (st_pop 0 h2 h3 true _ _ _).seq <|
    (st_pop 0 h2 h3 true _ _ _).seq <|
    (st_ftE2 0 h2 h3 cp cp_le [false] v _ _ _).seq <|
    (st_ftE3 0 h2 h3 cp cp_le [false] dd _ _ _).seq <|
    (st_ftE2 0 h2 h3 w3 w3_le [true, false] ll _ _ _).seq <|
    (msgLoop_within qs _ _).seq <|
    (st_pre2 0 h2 h3 [false] _ _ _).seq <|
    (st_rev3 0 h2 h3 _ _ _).seq (st_rev2 0 h2 h3 _ _ _)
  refine ⟨_, ?_, Within.congr_res h ?_⟩
  · have hm := len_mOut qs
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_reverse, len_cp, len_w3,
      Encoding.frame_length]
    omega
  · congr 1
    simp [List.reverse_append, List.append_assoc]
def convOutR : Routine 254 :=
  sequence (popR 1) <|
  sequence (ftE 1 3 one []) <|
  sequence (ftE 1 2 none0 []) <|
  sequence (prependR 2 [true, true]) <|
  sequence (ftE 1 2 cp [false]) <|
  sequence (revR 3 1) (revR 2 1)
theorem convOut_within (x a v : List Bool) :
    ∃ B ≤ 40 * ((true :: (Encoding.frame x ++ (Encoding.frame a ++ (Encoding.frame v ++ [])))).length + 1),
      Within convOutR (st 1 (true :: (Encoding.frame x ++ (Encoding.frame a ++ (Encoding.frame v ++ [])))) [] []) B
        (st 1 (true :: true :: (Encoding.frame v ++ x)) [] []) := by
  have h2 : (1 : Fin 256) ≠ 2 := by decide
  have h3 : (1 : Fin 256) ≠ 3 := by decide
  have h := (st_pop 1 h2 h3 true _ [] []).seq <|
    (st_ftE3 1 h2 h3 one one_le [] x _ _ _).seq <|
    (st_ftE2 1 h2 h3 none0 none0_le [] a _ _ _).seq <|
    (st_pre2 1 h2 h3 [true, true] _ _ _).seq <|
    (st_ftE2 1 h2 h3 cp cp_le [false] v [] _ _).seq <|
    (st_rev3 1 h2 h3 _ _ _).seq (st_rev2 1 h2 h3 _ _ _)
  refine ⟨_, ?_, Within.congr_res h ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil, List.length_reverse, len_cp,
      flat_one, flat_none0, Encoding.frame_length]
    omega
  · congr 1
    simp [List.reverse_append, List.append_assoc, flat_one, flat_none0, frame_eq]
end ADCConv
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Counting Counting.StackMachine Counting.Executable
namespace ADCConv
def theirInput (ell : ℕ) (D : Vista) (msgs : List (Vista × ℕ)) (d : ℕ) : List Bool :=
  Encoding.frame ((Encoding.optional Encoding.natural).encode none) ++ Encoding.natural.encode ell ++
    Encoding.frame (Encoding.vista.encode D) ++
    Encoding.frame ((Encoding.list (Encoding.product Encoding.vista Encoding.natural)).encode msgs) ++
    Encoding.natural.encode d
def ourInput (ell : ℕ) (D : Vista) (msgs : List (Vista × ℕ)) (d : ℕ) : List Bool :=
  AnonymousDirectedCounting.Exact.localInput ell (true :: Encoding.vista.encode D) d
    (msgs.map (fun m => (true :: Encoding.vista.encode m.1, m.2)))
def theirOutput (o : Option ℕ) (ell : ℕ) (D : Vista) : List Bool :=
  true :: (Encoding.frame ((Encoding.optional Encoding.natural).encode o) ++ Encoding.natural.encode ell ++
    Encoding.frame (Encoding.vista.encode D))
def ourOutput (o : Option ℕ) (D : Vista) : List Bool :=
  AnonymousDirectedCounting.Exact.localOutput (true :: Encoding.vista.encode D) o
theorem inputStore_st (x : List Bool) : Routine.inputStore 254 x = st 0 x [] [] := by
  funext r
  simp only [Routine.inputStore, st]
  split_ifs <;> rfl
theorem outputStore_st (x : List Bool) : Routine.outputStore 254 x = st 1 x [] [] := by
  funext r
  simp only [Routine.outputStore, st]
  split_ifs <;> rfl
theorem convIn_exists : ∃ (R : Routine 254) (C k : ℕ), ∀ (ell : ℕ) (D : Vista)
    (msgs : List (Vista × ℕ)) (d : ℕ),
    ∃ time ≤ C * ((ourInput ell D msgs d).length + 1) ^ k,
      Routine.Executes R (Routine.inputStore 254 (ourInput ell D msgs d)) time
        (Routine.inputStore 254 (theirInput ell D msgs d)) := by
  refine ⟨convInR, 40, 1, ?_⟩
  intro ell D msgs d
  obtain ⟨B, hB, t, ht, ex⟩ := convIn_within ell.bits (Encoding.vista.encode D) d.bits msgs.length.bits (qsOf msgs)
  have hin : ourInput ell D msgs d = _ := ourIn_eq ell (Encoding.vista.encode D) msgs d
  have hout : theirInput ell D msgs d = _ := theirIn_eq ell D msgs d
  refine ⟨t, ?_, ?_⟩
  · rw [hin, pow_one]; omega
  · rw [inputStore_st, inputStore_st, hin, hout]
    simpa only [List.append_assoc] using ex
theorem ourOut_eq (o : Option ℕ) (D : Vista) :
    ourOutput o D = true :: true :: (Encoding.frame (Encoding.vista.encode D) ++
      (Encoding.optional Encoding.natural).encode o) := by
  cases o <;>
    simp [ourOutput, AnonymousDirectedCounting.Exact.localOutput, AnonymousDirectedCounting.Exact.encodeNat,
      encodeBits_eq, Encoding.optional, Encoding.frame, nat_enc]
theorem theirOut_eq (o : Option ℕ) (ell : ℕ) (D : Vista) :
    theirOutput o ell D = true :: (Encoding.frame ((Encoding.optional Encoding.natural).encode o) ++
      (Encoding.frame ell.bits ++ (Encoding.frame (Encoding.vista.encode D) ++ []))) := by
  simp [theirOutput, nat_enc, List.append_assoc]
theorem convOut_exists : ∃ (R : Routine 254) (C k : ℕ), ∀ (o : Option ℕ) (ell : ℕ) (D : Vista),
    ∃ time ≤ C * ((theirOutput o ell D).length + 1) ^ k,
      Routine.Executes R (Routine.outputStore 254 (theirOutput o ell D)) time
        (Routine.outputStore 254 (ourOutput o D)) := by
  refine ⟨convOutR, 40, 1, ?_⟩
  intro o ell D
  obtain ⟨B, hB, t, ht, ex⟩ :=
    convOut_within ((Encoding.optional Encoding.natural).encode o) ell.bits (Encoding.vista.encode D)
  refine ⟨t, ?_, ?_⟩
  · rw [theirOut_eq, pow_one]; omega
  · rw [outputStore_st, outputStore_st, theirOut_eq, ourOut_eq]
    exact ex
end ADCConv
end
section
set_option autoImplicit false
open Counting Counting.StackMachine Counting.Executable
namespace P3G
def optNat : Option ℕ → List Bool
  | none => [false]
  | some a => true :: Encoding.natural.encode a
def theirInput (ell : ℕ) (D : Vista) (msgs : List (Vista × ℕ)) (d : ℕ) : List Bool :=
  Encoding.frame (optNat none) ++ Encoding.natural.encode ell ++
    Encoding.frame (Encoding.vista.encode D) ++
    Encoding.frame ((Encoding.list (Encoding.product Encoding.vista Encoding.natural)).encode msgs) ++
    Encoding.natural.encode d
def ourInput (ell : ℕ) (D : Vista) (msgs : List (Vista × ℕ)) (d : ℕ) : List Bool :=
  AnonymousDirectedCounting.Exact.localInput ell (true :: Encoding.vista.encode D) d
    (msgs.map (fun m => (true :: Encoding.vista.encode m.1, m.2)))
def theirOutput (o : Option ℕ) (ell : ℕ) (D : Vista) : List Bool :=
  true :: (Encoding.frame (optNat o) ++ Encoding.natural.encode ell ++
    Encoding.frame (Encoding.vista.encode D))
def ourOutput (o : Option ℕ) (D : Vista) : List Bool :=
  AnonymousDirectedCounting.Exact.localOutput (true :: Encoding.vista.encode D) o
def advT : Bool → LocalState → List (Vista × ℕ) → ℕ → Option LocalState
  | true => advanceCore?
  | false => advance?
def schedOut : Bool → ℕ → Vista → Option ℕ
  | true => coreScheduledOutput
  | false => scheduledOutput
theorem advT_active (core : Bool) (state : LocalState) (received : List (Vista × ℕ)) (degree : ℕ)
    (vista : Vista) (active : state.output = none) (positive : 0 < state.leaders)
    (updated : updateVista? state.vista received degree = some vista) :
    advT core state received degree =
      some { state with vista := vista, output := schedOut core state.leaders vista } := by
  cases core
  · exact advance_active_of_update state received degree vista active positive updated
  · exact advanceCore_active_of_update state received degree vista active positive updated
theorem optNat_eq (o : Option ℕ) : optNat o = (Encoding.optional Encoding.natural).encode o := by
  cases o <;> rfl
theorem theirInput_eq (ell : ℕ) (D : Vista) (msgs : List (Vista × ℕ)) (d : ℕ) :
    theirInput ell D msgs d = ADCConv.theirInput ell D msgs d := by
  unfold theirInput ADCConv.theirInput; rw [optNat_eq]
theorem theirOutput_eq (o : Option ℕ) (ell : ℕ) (D : Vista) :
    theirOutput o ell D = ADCConv.theirOutput o ell D := by
  unfold theirOutput ADCConv.theirOutput; rw [optNat_eq]
theorem convIn_exists : ∃ (R : Routine 254) (C k : ℕ), ∀ (ell : ℕ) (D : Vista)
    (msgs : List (Vista × ℕ)) (d : ℕ),
    ∃ time ≤ C * ((ourInput ell D msgs d).length + 1) ^ k,
      Routine.Executes R (Routine.inputStore 254 (ourInput ell D msgs d)) time
        (Routine.inputStore 254 (theirInput ell D msgs d)) := by
  obtain ⟨R, C, k, h⟩ := ADCConv.convIn_exists
  refine ⟨R, C, k, fun ell D msgs d => ?_⟩
  rw [theirInput_eq]
  exact h ell D msgs d
theorem convOut_exists : ∃ (R : Routine 254) (C k : ℕ), ∀ (o : Option ℕ) (ell : ℕ) (D : Vista),
    ∃ time ≤ C * ((theirOutput o ell D).length + 1) ^ k,
      Routine.Executes R (Routine.outputStore 254 (theirOutput o ell D)) time
        (Routine.outputStore 254 (ourOutput o D)) := by
  obtain ⟨R, C, k, h⟩ := ADCConv.convOut_exists
  refine ⟨R, C, k, fun o ell D => ?_⟩
  rw [theirOutput_eq]
  exact h o ell D
theorem advance_exists (core : Bool) : ∃ (R : Routine 254) (C k : ℕ), ∀ (ell : ℕ) (D : Vista)
    (msgs : List (Vista × ℕ)) (d : ℕ), D.valid = true →
    (∀ m ∈ msgs, m.1.valid = true ∧ 0 < m.2 ∧ (m.1.node m.1.bottom).level = (D.node D.bottom).level) →
    ∀ st : LocalState, advT core ⟨ell, D, none⟩ msgs d = some st →
    ∃ time ≤ C * ((theirInput ell D msgs d).length + 1) ^ k,
      Routine.Executes R (Routine.inputStore 254 (theirInput ell D msgs d)) time
        (Routine.outputStore 254 (theirOutput st.output st.leaders st.vista)) := by
  obtain ⟨C, k, poly⟩ := StackMachine.ProtocolAdvance.complete_polynomial core
  refine ⟨StackMachine.ProtocolAdvance.complete core, C, k, ?_⟩
  intro ell D msgs d hv hm st hst
  have hin : StackMachine.ProtocolAdvance.inputWord ⟨ell, D, none⟩ msgs d = theirInput ell D msgs d := by
    rw [StackMachine.ProtocolAdvance.inputWord_fields]; rfl
  have htr : StackMachine.ProtocolAdvance.transition core ⟨ell, D, none⟩ msgs d = some st := by
    cases core <;> simpa [StackMachine.ProtocolAdvance.transition, advT] using hst
  have hout : StackMachine.ProtocolAdvance.outputWord (some st) = theirOutput st.output st.leaders st.vista := by
    show true :: StackMachine.ProtocolAdvance.stateWord st = _
    rw [StackMachine.ProtocolAdvance.stateWord_fields, theirOutput, optNat_eq]
  obtain ⟨time, hb, run⟩ := poly ⟨ell, D, none⟩ msgs d hv hm
  rw [htr, hout, hin] at run
  rw [hin] at hb
  exact ⟨time, hb, run⟩
end P3G
end
section
set_option autoImplicit false
namespace Counting.Executable
open Counting.TimingProtocolLocal
namespace CanonUniq
theorem lex_iff_not_reverse (left right : List Nat) :
    lexLE left right = true ↔ ¬List.Lex (·<·) right left := by
  induction left generalizing right with
  | nil => simp [lexLE]
  | cons a left ih =>
    cases right with
    | nil => simp [lexLE]
    | cons b right =>
      by_cases same : a = b
      · subst b
        simpa [lexLE, List.cons_lex_cons_iff] using ih right
      · simp only [lexLE, beq_iff_eq, same, if_false, decide_eq_true_eq,
          List.cons_lex_cons_iff, Ne.symm same, false_and, or_false]
        omega
theorem lex_iff_le (left right : List Nat) : lexLE left right = true ↔ left ≤ right := by
  rw [lex_iff_not_reverse]
  change ¬right < left ↔ left ≤ right
  exact not_lt
theorem lex_trans (a b c : List Nat) (h1 : lexLE a b = true) (h2 : lexLE b c = true) :
    lexLE a c = true :=
  (lex_iff_le _ _).mpr (le_trans ((lex_iff_le _ _).mp h1) ((lex_iff_le _ _).mp h2))
theorem lex_total (a b : List Nat) : lexLE a b = true ∨ lexLE b a = true :=
  (le_total a b).imp ((lex_iff_le _ _).mpr) ((lex_iff_le _ _).mpr)
theorem lex_antisymm (a b : List Nat) (h1 : lexLE a b = true) (h2 : lexLE b a = true) : a = b :=
  le_antisymm ((lex_iff_le _ _).mp h1) ((lex_iff_le _ _).mp h2)
theorem pairs_injective :
    Function.Injective (fun values : List (Nat × Nat) => values.flatMap (fun edge => [edge.1, edge.2])) := by
  intro first second equal
  induction first generalizing second with
  | nil =>
    cases second with
    | nil => rfl
    | cons pair rest => simp at equal
  | cons pair rest ih =>
    cases second with
    | nil => simp at equal
    | cons other tail =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at equal
      have pairEqual : pair = other := Prod.ext equal.1 equal.2.1
      exact congrArg₂ List.cons pairEqual (ih equal.2.2)
theorem parentNumber_injective :
    Function.Injective (fun parent : Option Nat => (parent.map (· + 1)).getD 0) := by
  intro first second equal
  cases first <;> cases second <;> simp_all
theorem key_injective : Function.Injective Node.key := by
  intro first second equal
  rcases first with ⟨level, parent, leader, degree, incoming⟩
  rcases second with ⟨level', parent', leader', degree', incoming'⟩
  simp only [Node.key, List.cons_append, List.nil_append, List.cons.injEq] at equal
  obtain ⟨levels, leaders, parents, degrees, edges⟩ := equal
  have parentEqual := parentNumber_injective parents
  have leaderEqual : leader = leader' := by cases leader <;> cases leader' <;> simp_all
  have edgeEqual := pairs_injective edges
  subst level'
  subst parent'
  subst leader'
  subst degree'
  subst incoming'
  rfl
theorem key_antisymm (a b : Node) (h1 : lexLE a.key b.key = true) (h2 : lexLE b.key a.key = true) :
    a = b :=
  key_injective (lex_antisymm _ _ h1 h2)
theorem pairwise_eq {α : Type} (rel : α → α → Prop) (antisymm : ∀ a b, rel a b → rel b a → a = b) :
    ∀ (l1 l2 : List α), l1.Pairwise rel → l2.Pairwise rel → l1.Nodup → l2.Nodup →
      (∀ x, x ∈ l1 ↔ x ∈ l2) → l1 = l2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 _ _ _ _ mem
    symm
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    simpa using (mem x).mpr hx
  | cons a t ih =>
    intro l2 h1 h2 n1 n2 mem
    cases l2 with
    | nil => simpa using (mem a).mp List.mem_cons_self
    | cons b s =>
      have hab : a = b := by
        by_contra hne
        have ha : a ∈ s := by
          rcases List.mem_cons.mp ((mem a).mp List.mem_cons_self) with h | h
          · exact absurd h hne
          · exact h
        have hb : b ∈ t := by
          rcases List.mem_cons.mp ((mem b).mpr List.mem_cons_self) with h | h
          · exact absurd h.symm hne
          · exact h
        exact hne (antisymm a b ((List.pairwise_cons.mp h1).1 b hb) ((List.pairwise_cons.mp h2).1 a ha))
      subst hab
      congr 1
      apply ih s (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2
        (List.nodup_cons.mp n1).2 (List.nodup_cons.mp n2).2
      intro x
      by_cases hx : x = a
      · subst hx
        exact ⟨fun h => absurd h (List.nodup_cons.mp n1).1, fun h => absurd h (List.nodup_cons.mp n2).1⟩
      · have := mem x
        simp only [List.mem_cons, hx, false_or] at this
        exact this
def pre (S : Vista) (r : Nat) : CanonicalState :=
  (List.range r).foldl (canonicalLevel S) (#[], Array.replicate S.nodes.size 0)
theorem pre_succ (S : Vista) (r : Nat) : pre S (r + 1) = canonicalLevel S (pre S r) r := by
  simp only [pre, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
theorem pre_safe (S : Vista) (valid : NodesValid S) (r : Nat) :
    SafeState S (lowerNodes S r) (pre S r) := by
  induction r with
  | zero =>
      simp only [pre, List.range_zero, List.foldl_nil, lowerNodes_zero]
      refine ⟨?_, ?_, by simp, ?_⟩
      · exact ⟨by simp, by simp, by simp, by simp, by simp⟩
      · intro i hi; simp at hi
      · intro j hj; simp at hj
  | succ r ih => rw [pre_succ]; exact ih.level valid r
theorem levelNodes_above (S : Vista) (level : Nat)
    (above : S.nodes.foldl (fun n node => max n node.level) 0 < level) : levelNodes S level = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro index member
  simp only [levelNodes, List.mem_filter, List.mem_range, beq_iff_eq] at member
  have bound := node_level_le_max S index member.1
  omega
theorem pre_padded (S : Vista) (extra : Nat) :
    pre S (S.nodes.foldl (fun n node => max n node.level) 0 + 1 + extra) = canonicalState S := by
  induction extra with
  | zero => rfl
  | succ extra ih =>
    have hl := levelNodes_above S (S.nodes.foldl (fun n node => max n node.level) 0 + 1 + extra) (by omega)
    rw [← Nat.add_assoc, pre_succ, ih]
    simp only [canonicalLevel, hl, List.mergeSort_nil, List.foldl_nil]
theorem intern_prefix (nodes : Array Node) (node : Node) :
    nodes.toList <+: (intern nodes node).1.toList := by
  unfold intern
  split <;> simp
theorem insertFold_mono (S : Vista) (L : List Nat) (st : CanonicalState) :
    st.1.toList <+: (L.foldl (canonicalInsert S) st).1.toList ∧
    ∀ j, j ∉ L → (L.foldl (canonicalInsert S) st).2[j]? = st.2[j]? := by
  induction L generalizing st with
  | nil => exact ⟨List.prefix_refl _, fun _ _ => rfl⟩
  | cons i rest ih =>
    obtain ⟨h1, h2⟩ := ih (canonicalInsert S st i)
    refine ⟨(intern_prefix _ _).trans h1, ?_⟩
    intro j hj
    rw [List.foldl_cons, h2 j (fun h => hj (List.mem_cons_of_mem _ h))]
    have hne : i ≠ j := fun e => hj (e ▸ List.mem_cons_self)
    simp [canonicalInsert, Array.set!_eq_setIfInBounds, hne]
theorem pre_mono (S : Vista) (r : Nat) : ∀ c, r ≤ c →
    (pre S r).1.toList <+: (pre S c).1.toList ∧
    ∀ j, (S.node j).level < r → (pre S c).2[j]? = (pre S r).2[j]? := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base => exact ⟨List.prefix_refl _, fun _ _ => rfl⟩
  | succ c hrc ih =>
    rw [pre_succ]
    obtain ⟨m1, m2⟩ := insertFold_mono S ((levelNodes S c).mergeSort (fun i j =>
      lexLE (referenceMap (pre S c).2 (S.node i)).key (referenceMap (pre S c).2 (S.node j)).key)) (pre S c)
    refine ⟨ih.1.trans m1, ?_⟩
    intro j hj
    rw [← ih.2 j hj]
    apply m2
    intro hm
    rw [List.mem_mergeSort] at hm
    simp only [levelNodes, List.mem_filter, List.mem_range, beq_iff_eq] at hm
    omega
end CanonUniq
end Counting.Executable
namespace Counting.Executable
open Counting.TimingProtocolLocal
namespace CanonUniq
def ordr (S : Vista) (r : Nat) : List Nat :=
  (levelNodes S r).mergeSort (fun i j =>
    lexLE (referenceMap (pre S r).2 (S.node i)).key (referenceMap (pre S r).2 (S.node j)).key)
def nlist (S : Vista) (r : Nat) : List Node :=
  (ordr S r).map (fun i => referenceMap (pre S r).2 (S.node i))
theorem mem_ordr (S : Vista) (r i : Nat) : i ∈ ordr S r ↔ i < S.nodes.size ∧ (S.node i).level = r := by
  simp only [ordr, List.mem_mergeSort, levelNodes, List.mem_filter, List.mem_range, beq_iff_eq]
theorem insertFold_fst (S : Vista) (L : List Nat) (st : CanonicalState)
    (sep : ∀ i ∈ L, ∀ j ∈ L, (∀ p, (S.node j).parent = some p → i ≠ p) ∧
      ∀ e ∈ (S.node j).incoming, i ≠ e.1) :
    (L.foldl (canonicalInsert S) st).1 =
      (L.map (fun i => referenceMap st.2 (S.node i))).foldl (fun A n => (intern A n).1) st.1 := by
  induction L generalizing st with
  | nil => rfl
  | cons i rest ih =>
    rw [List.foldl_cons, ih (canonicalInsert S st i)
      (fun a ha b hb => sep a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))]
    simp only [List.map_cons, List.foldl_cons]
    have same : rest.map (fun j => referenceMap (canonicalInsert S st i).2 (S.node j)) =
        rest.map (fun j => referenceMap st.2 (S.node j)) := by
      apply List.map_congr_left
      intro j hj
      exact referenceMap_set_ne _ _ _ _
        (sep i List.mem_cons_self j (List.mem_cons_of_mem _ hj)).1
        (sep i List.mem_cons_self j (List.mem_cons_of_mem _ hj)).2
    rw [same]
    rfl
theorem pre_step (S : Vista) (valid : S.valid = true) (r : Nat) :
    (pre S (r + 1)).1 = (nlist S r).foldl (fun A n => (intern A n).1) (pre S r).1 := by
  rw [pre_succ]
  apply insertFold_fst
  intro i hi j hj
  have hi' := (mem_ordr S r i).mp hi
  have hj' := (mem_ordr S r j).mp hj
  have refs := references_lower_of_valid S valid j hj'.1
  constructor
  · intro p hp e
    subst e
    have := (mem_lowerNodes _ _ _).mp (refs.1 i hp)
    omega
  · intro e he e'
    have := (mem_lowerNodes _ _ _).mp (refs.2 e he)
    rw [← e'] at this
    omega
theorem pre_eq_canonical (S : Vista) (r : Nat) :
    ∃ M, r ≤ M ∧ canonicalState S = pre S M :=
  ⟨S.nodes.foldl (fun n node => max n node.level) 0 + 1 + r, by omega, (pre_padded S r).symm⟩
theorem canonicalize_nodes (S : Vista) : (canonicalize S).nodes = (canonicalState S).1 := by
  rw [canonicalize_eq_fold]
theorem canonicalize_node (S : Vista) (k : Nat) :
    (canonicalize S).node k = (Vista.mk (canonicalState S).1 0).node k := by
  rw [canonicalize_eq_fold]
  rfl
theorem bottom_inside (V : Vista) (valid : V.valid = true) : V.bottom < V.nodes.size := by
  simp only [Vista.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
  exact valid.1.1.1
theorem map_final (S : Vista) (r j : Nat) (hj : (S.node j).level < r) :
    (canonicalState S).2[j]?.getD 0 = (pre S r).2[j]?.getD 0 := by
  obtain ⟨M, hM, eq⟩ := pre_eq_canonical S r
  rw [eq, (pre_mono S r M hM).2 j hj]
theorem prefix_extends (S : Vista) (r : Nat) :
    Extends ⟨(pre S r).1, 0⟩ (canonicalize S) ∧ (pre S r).1.size ≤ (canonicalize S).nodes.size := by
  obtain ⟨M, hM, eq⟩ := pre_eq_canonical S r
  obtain ⟨extra, hextra⟩ := (pre_mono S r M hM).1
  have hsize : (pre S r).1.size ≤ (canonicalize S).nodes.size := by
    rw [canonicalize_nodes, eq, ← Array.length_toList, ← Array.length_toList (xs := (pre S M).1), ← hextra]
    simp
  refine ⟨?_, hsize⟩
  intro idx hidx
  rw [canonicalize_node, eq]
  simp only [Vista.node]
  rw [← Array.getElem?_toList, ← Array.getElem?_toList, ← hextra,
    List.getElem?_append_left (by simpa using hidx)]
theorem low_inside (S : Vista) (valid : S.valid = true) (r k : Nat)
    (hk : k < (canonicalize S).nodes.size) (hl : ((canonicalize S).node k).level < r) :
    k < (pre S r).1.size := by
  obtain ⟨i, hi, hik⟩ := canonicalize_covered S (nodesValid_of_valid S valid) k hk
  have rel := canonicalize_relabels S valid i hi
  rw [hik] at rel
  have hli : (S.node i).level < r := by
    have := congrArg Node.level rel
    simp only [referenceMap] at this
    omega
  rw [← hik, map_final S r i hli]
  exact (pre_safe S (nodesValid_of_valid S valid) r).bounded i ((mem_lowerNodes _ _ _).mpr ⟨hi, hli⟩)
theorem relabel_agree (S : Vista) (valid : S.valid = true) (r i : Nat) (hi : i < S.nodes.size)
    (hl : (S.node i).level ≤ r) :
    referenceMap (pre S r).2 (S.node i) = referenceMap (canonicalState S).2 (S.node i) := by
  have refs := references_lower_of_valid S valid i hi
  apply referenceMap_congr
  · intro p hp
    have := (mem_lowerNodes _ _ _).mp (refs.1 p hp)
    exact (map_final S r p (by omega)).symm
  · intro e he
    have := (mem_lowerNodes _ _ _).mp (refs.2 e he)
    exact (map_final S r e.1 (by omega)).symm
theorem mem_nlist (S : Vista) (valid : S.valid = true) (r : Nat) (n : Node) :
    n ∈ nlist S r ↔ ∃ k, k < (canonicalize S).nodes.size ∧ ((canonicalize S).node k).level = r ∧
      (canonicalize S).node k = n := by
  have bounded := (canonicalState_correct S valid).2.1
  constructor
  · intro hn
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
    have hi' := (mem_ordr S r i).mp hi
    refine ⟨(canonicalState S).2[i]?.getD 0, ?_, ?_, ?_⟩
    · rw [canonicalize_nodes]; exact bounded i hi'.1
    · rw [canonicalize_relabels S valid i hi'.1]; exact hi'.2
    · rw [canonicalize_relabels S valid i hi'.1, relabel_agree S valid r i hi'.1 (le_of_eq hi'.2)]
  · rintro ⟨k, hk, hkl, rfl⟩
    obtain ⟨i, hi, hik⟩ := canonicalize_covered S (nodesValid_of_valid S valid) k hk
    have rel := canonicalize_relabels S valid i hi
    rw [hik] at rel
    have hli : (S.node i).level = r := by
      rw [rel] at hkl
      exact hkl
    apply List.mem_map.mpr
    refine ⟨i, (mem_ordr S r i).mpr ⟨hi, hli⟩, ?_⟩
    rw [rel, relabel_agree S valid r i hi (le_of_eq hli)]
theorem nlist_nodup (S : Vista) (valid : S.valid = true) (r : Nat) : (nlist S r).Nodup := by
  have vV := canonicalize_valid S valid
  have bounded := (canonicalState_correct S valid).2.1
  apply List.Nodup.map_on _ ((levelNodes_nodup S r).mergeSort)
  intro i hi j hj equal
  have hi' := (mem_ordr S r i).mp hi
  have hj' := (mem_ordr S r j).mp hj
  rw [relabel_agree S valid r i hi'.1 (le_of_eq hi'.2), relabel_agree S valid r j hj'.1 (le_of_eq hj'.2),
    ← canonicalize_relabels S valid i hi'.1, ← canonicalize_relabels S valid j hj'.1] at equal
  have same := node_index_injective _ vV _ _ (by rw [canonicalize_nodes]; exact bounded i hi'.1)
    (by rw [canonicalize_nodes]; exact bounded j hj'.1) equal
  have di := canonicalize_decode S valid i hi'.1
  have dj := canonicalize_decode S valid j hj'.1
  rw [hi'.2] at di
  rw [hj'.2] at dj
  apply decodeNode_injective S valid r i j hi'.1 hj'.1 hi'.2 hj'.2
  rw [← di, ← dj, same]
theorem nlist_sorted (S : Vista) (r : Nat) :
    (nlist S r).Pairwise (fun a b => lexLE a.key b.key = true) := by
  unfold nlist ordr
  rw [List.pairwise_map]
  apply List.pairwise_mergeSort
  · intro a b c h1 h2
    exact lex_trans _ _ _ h1 h2
  · intro a b
    rcases lex_total (referenceMap (pre S r).2 (S.node a)).key (referenceMap (pre S r).2 (S.node b)).key
      with h | h <;> simp [h]
theorem wellFormed_prefix (old new : Vista) (ext : Extends old new) (le : old.nodes.size ≤ new.nodes.size)
    (wf : WellFormed new) : WellFormed old := by
  intro idx hidx
  rcases wf idx (lt_of_lt_of_le hidx le) with hz | ⟨p, hp, hpi, hpl, inc⟩
  · left; rw [← ext idx hidx]; exact hz
  · right
    refine ⟨p, by rw [← ext idx hidx]; exact hp, hpi, ?_, ?_⟩
    · rw [← ext idx hidx, ← ext p (hpi.trans hidx)]; exact hpl
    · intro e he
      rw [← ext idx hidx] at he
      obtain ⟨h1, h2⟩ := inc e he
      exact ⟨h1, by rw [← ext idx hidx, ← ext e.1 (h1.trans hidx)]; exact h2⟩
theorem decodedLevel_eq_levels' (V : Vista) (valid : V.valid = true) (t : Nat)
    (hl : (V.node V.bottom).level = t) (r : Nat) :
    decodedLevel V r = levels t (decodeNode V t V.bottom) r := by
  subst hl
  exact decodedLevel_eq_levels V valid r
theorem decode_congr_nodes (A B : Vista) (h : A.nodes = B.nodes) :
    ∀ d i, decodeNode A d i = decodeNode B d i := by
  have hn : ∀ i, A.node i = B.node i := by intro i; simp [Vista.node, h]
  intro d
  induction d with
  | zero => intro i; simp only [decodeNode, hn i]; rfl
  | succ d ih =>
    intro i
    have ih' : decodeNode A d = decodeNode B d := funext ih
    simp only [decodeNode, hn i, ih']; rfl
theorem cross (X Y : Vista) (hX : X.valid = true) (hY : Y.valid = true) (r : Nat) (R : Array Node)
    (hRX : (pre X r).1 = R) (hRY : (pre Y r).1 = R)
    (hlev : decodedLevel (canonicalize X) r = decodedLevel (canonicalize Y) r)
    (k : Nat) (hk : k < (canonicalize X).nodes.size) (hkl : ((canonicalize X).node k).level = r) :
    ∃ k', k' < (canonicalize Y).nodes.size ∧ ((canonicalize Y).node k').level = r ∧
      (canonicalize Y).node k' = (canonicalize X).node k := by
  have vX := canonicalize_valid X hX
  have vY := canonicalize_valid Y hY
  obtain ⟨extX, sizeX⟩ := prefix_extends X r
  obtain ⟨extY, sizeY⟩ := prefix_extends Y r
  rw [hRX] at extX sizeX
  rw [hRY] at extY sizeY
  have lowX : ∀ a, a < (canonicalize X).nodes.size → ((canonicalize X).node a).level < r → a < R.size := by
    intro a ha hl; rw [← hRX]; exact low_inside X hX r a ha hl
  have lowY : ∀ a, a < (canonicalize Y).nodes.size → ((canonicalize Y).node a).level < r → a < R.size := by
    intro a ha hl; rw [← hRY]; exact low_inside Y hY r a ha hl
  have wfR : WellFormed ⟨R, 0⟩ := wellFormed_prefix _ _ extX sizeX (wellFormed_of_valid _ vX)
  have decX : ∀ a, a < R.size → ∀ d, ((canonicalize X).node a).level = d →
      decodeNode (canonicalize X) d a = decodeNode ⟨R, 0⟩ d a := by
    intro a ha d hd
    have h := decodeNode_eq_of_extends ⟨R, 0⟩ (canonicalize X) wfR extX a ha
    rw [← extX a ha, hd] at h
    exact h
  have decY : ∀ a, a < R.size → ∀ d, ((canonicalize Y).node a).level = d →
      decodeNode (canonicalize Y) d a = decodeNode ⟨R, 0⟩ d a := by
    intro a ha d hd
    have h := decodeNode_eq_of_extends ⟨R, 0⟩ (canonicalize Y) wfR extY a ha
    rw [← extY a ha, hd] at h
    exact h
  have injR : ∀ d a b, a < R.size → b < R.size → ((canonicalize X).node a).level = d →
      ((canonicalize X).node b).level = d → decodeNode ⟨R, 0⟩ d a = decodeNode ⟨R, 0⟩ d b → a = b := by
    intro d a b ha hb la lb equal
    apply decodeNode_injective _ vX d a b (lt_of_lt_of_le ha sizeX) (lt_of_lt_of_le hb sizeX) la lb
    rw [decX a ha d la, decX b hb d lb, equal]
  have member : decodeNode (canonicalize X) r k ∈ decodedLevel (canonicalize Y) r := by
    rw [← hlev]
    exact (mem_decodedLevel _ _ _).mpr ⟨k, hk, hkl, rfl⟩
  obtain ⟨k', hk', hkl', hdec⟩ := (mem_decodedLevel _ _ _).mp member
  refine ⟨k', hk', hkl', ?_⟩
  have nvX := nodeValid_of_valid _ vX k hk
  have nvY := nodeValid_of_valid _ vY k' hk'
  cases r with
  | zero =>
    obtain ⟨pX, dX, iX⟩ := nodeValid_zero _ k nvX hkl
    obtain ⟨pY, dY, iY⟩ := nodeValid_zero _ k' nvY hkl'
    apply node_eq_of_fields _ _ (hkl'.trans hkl.symm) (pY.trans pX.symm) _ (dY.trans dX.symm)
      (iY.trans iX.symm)
    have hz := hdec
    simp only [decodeNode] at hz
    exact hz
  | succ d =>
    obtain ⟨p, hp, hpk, lp, leadp, sortp, incp⟩ := nodeValid_positive _ k nvX (by omega)
    obtain ⟨p', hp', hpk', lp', leadp', sortp', incp'⟩ := nodeValid_positive _ k' nvY (by omega)
    have pR : p < R.size := lowX p (hpk.trans hk) (by omega)
    have pR' : p' < R.size := lowY p' (hpk'.trans hk') (by omega)
    have levp : ((canonicalize X).node p).level = d := by omega
    have levp' : ((canonicalize Y).node p').level = d := by omega
    have levpX' : ((canonicalize X).node p').level = d := by
      rw [extX p' pR', ← extY p' pR']; exact levp'
    have fst : decodeNode (canonicalize Y) d p' = decodeNode (canonicalize X) d p := by
      have := congrArg Prod.fst hdec
      simpa only [decodeNode, hp, hp', Option.getD_some] using this
    rw [decX p pR d levp, decY p' pR' d levp'] at fst
    have pp : p' = p := injR d p' p pR' pR levpX' levp fst
    subst pp
    have degree : ((canonicalize Y).node k').degree = ((canonicalize X).node k).degree := by
      have := congrArg (fun h : Counting.FullHistory (d + 1) => h.2.1) hdec
      simpa only [decodeNode] using this
    have msgs : bundleMessages (decodeNode (canonicalize Y) d) ((canonicalize Y).node k').incoming =
        bundleMessages (decodeNode (canonicalize X) d) ((canonicalize X).node k).incoming := by
      have := congrArg (fun h : Counting.FullHistory (d + 1) => h.2.2) hdec
      simpa only [decodeNode] using this
    have edgeX : ∀ e ∈ ((canonicalize X).node k).incoming, e.1 < R.size ∧
        ((canonicalize X).node e.1).level = d := by
      intro e he
      obtain ⟨h1, h2⟩ := incp e he
      exact ⟨lowX e.1 (h1.trans hk) (by omega), by omega⟩
    have edgeY : ∀ e ∈ ((canonicalize Y).node k').incoming, e.1 < R.size ∧
        ((canonicalize X).node e.1).level = d := by
      intro e he
      obtain ⟨h1, h2⟩ := incp' e he
      have hR := lowY e.1 (h1.trans hk') (by omega)
      exact ⟨hR, by rw [extX e.1 hR, ← extY e.1 hR]; omega⟩
    rw [bundleMessages_congr (decodeNode (canonicalize Y) d) (decodeNode ⟨R, 0⟩ d)
          ((canonicalize Y).node k').incoming (by
          intro e he
          have hR := (edgeY e he).1
          exact decY e.1 hR d (by rw [extY e.1 hR, ← extX e.1 hR]; exact (edgeY e he).2)),
        bundleMessages_congr (decodeNode (canonicalize X) d) (decodeNode ⟨R, 0⟩ d)
          ((canonicalize X).node k).incoming (by
          intro e he
          exact decX e.1 (edgeX e he).1 d (edgeX e he).2)] at msgs
    have inc := bundleMessages_eq_implies_bundles_eq (decodeNode ⟨R, 0⟩ d) _ _
      (sparse_of_countsSorted _ sortp') (sparse_of_countsSorted _ sortp) (by
        intro a ha b hb equal
        have ba : a.1 < R.size ∧ ((canonicalize X).node a.1).level = d := by
          rcases List.mem_append.mp ha with h | h
          · exact edgeY a h
          · exact edgeX a h
        have bb : b.1 < R.size ∧ ((canonicalize X).node b.1).level = d := by
          rcases List.mem_append.mp hb with h | h
          · exact edgeY b h
          · exact edgeX b h
        exact injR d a.1 b.1 ba.1 bb.1 ba.2 bb.2 equal) msgs
    apply node_eq_of_fields _ _ (hkl'.trans hkl.symm) (by rw [hp, hp']) _ degree inc
    rw [← leadp', ← leadp, extX p' pR, extY p' pR]
end CanonUniq
open CanonUniq in
theorem canonicalize_eq_of_decode (X Y : Vista) (hX : X.valid = true) (hY : Y.valid = true) (t : ℕ)
    (hXl : (X.node X.bottom).level = t) (hYl : (Y.node Y.bottom).level = t)
    (h : decodeNode X t X.bottom = decodeNode Y t Y.bottom) :
    canonicalize X = canonicalize Y := by
  have vX := canonicalize_valid X hX
  have vY := canonicalize_valid Y hY
  have blX : ((canonicalize X).node (canonicalize X).bottom).level = t :=
    (canonicalize_bottom_level X hX).trans hXl
  have blY : ((canonicalize Y).node (canonicalize Y).bottom).level = t :=
    (canonicalize_bottom_level Y hY).trans hYl
  have bhX : decodeNode (canonicalize X) t (canonicalize X).bottom = decodeNode X t X.bottom := by
    have := canonicalize_bottom_history X hX
    unfold Vista.denotes at this
    rw [hXl] at this
    exact this
  have bhY : decodeNode (canonicalize Y) t (canonicalize Y).bottom = decodeNode Y t Y.bottom := by
    have := canonicalize_bottom_history Y hY
    unfold Vista.denotes at this
    rw [hYl] at this
    exact this
  have hb : decodeNode (canonicalize X) t (canonicalize X).bottom =
      decodeNode (canonicalize Y) t (canonicalize Y).bottom := bhX.trans (h.trans bhY.symm)
  have hlev : ∀ r, decodedLevel (canonicalize X) r = decodedLevel (canonicalize Y) r := by
    intro r
    rw [decodedLevel_eq_levels' _ vX t blX r, decodedLevel_eq_levels' _ vY t blY r, hb]
  have preEq : ∀ r, (pre X r).1 = (pre Y r).1 := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [pre_step X hX r, pre_step Y hY r, ← ih]
      congr 1
      apply pairwise_eq _ key_antisymm _ _ (nlist_sorted X r) (nlist_sorted Y r)
        (nlist_nodup X hX r) (nlist_nodup Y hY r)
      intro n
      rw [mem_nlist X hX r, mem_nlist Y hY r]
      constructor
      · rintro ⟨k, hk, hkl, rfl⟩
        exact cross X Y hX hY r _ rfl ih.symm (hlev r) k hk hkl
      · rintro ⟨k, hk, hkl, rfl⟩
        exact cross Y X hY hX r _ rfl ih (hlev r).symm k hk hkl
  have nodesEq : (canonicalize X).nodes = (canonicalize Y).nodes := by
    rw [canonicalize_nodes, canonicalize_nodes,
      ← pre_padded X (Y.nodes.foldl (fun n node => max n node.level) 0),
      ← pre_padded Y (X.nodes.foldl (fun n node => max n node.level) 0)]
    rw [show X.nodes.foldl (fun n node => max n node.level) 0 + 1 +
        Y.nodes.foldl (fun n node => max n node.level) 0 =
        Y.nodes.foldl (fun n node => max n node.level) 0 + 1 +
        X.nodes.foldl (fun n node => max n node.level) 0 by omega]
    exact preEq _
  have congrDec := decode_congr_nodes _ _ nodesEq
  have nodeEq : ∀ i, (canonicalize X).node i = (canonicalize Y).node i := by
    intro i; simp [Vista.node, nodesEq]
  have bottomEq : (canonicalize X).bottom = (canonicalize Y).bottom := by
    apply decodeNode_injective _ vX t _ _ (bottom_inside _ vX)
      (by rw [nodesEq]; exact bottom_inside _ vY) blX (by rw [nodeEq]; exact blY)
    rw [hb, congrDec]
  generalize canonicalize X = A at nodesEq bottomEq
  generalize canonicalize Y = B at nodesEq bottomEq
  cases A
  cases B
  simp only at nodesEq bottomEq
  subst nodesEq bottomEq
  rfl
theorem canonicalize_initialVista (b : Bool) : canonicalize (initialVista b) = initialVista b := by
  rw [canonicalize_eq_fold]
  cases b <;> simp [canonicalState, initialVista, canonicalLevel, levelNodes, canonicalInsert, intern,
    referenceMap, Vista.node, Node.key, lexLE]
end Counting.Executable
end
section
set_option autoImplicit false
namespace AnonymousDirectedCounting.Exact
namespace P3G
open Counting.Executable
def toFull : (t : ℕ) → History t → Counting.FullHistory t
  | 0, h => (h : Bool)
  | t + 1, h =>
    let p : History t × ℕ × Multiset (History t) := h
    ((toFull t p.1, p.2.1, p.2.2.map (toFull t)) :
      Counting.FullHistory t × ℕ × Multiset (Counting.FullHistory t))
theorem toFull_injective : ∀ t, Function.Injective (toFull t)
  | 0 => fun _ _ h => h
  | t + 1 => fun (a b : History t × ℕ × Multiset (History t)) h => by
    have h' : ((toFull t a.1, a.2.1, a.2.2.map (toFull t)) :
        Counting.FullHistory t × ℕ × Multiset (Counting.FullHistory t)) =
        (toFull t b.1, b.2.1, b.2.2.map (toFull t)) := h
    simp only [Prod.mk.injEq] at h'
    exact Prod.ext (toFull_injective t h'.1)
      (Prod.ext h'.2.1 (Multiset.map_injective (toFull_injective t) h'.2.2))
variable {n : ℕ}
def lead (G : NetworkModel n) : Fin n → Bool := fun a => decide (a ∈ G.leaders)
theorem history_bridge (G : NetworkModel n) :
    ∀ t x, Counting.history G.arcs (lead G) t x = toFull t (history G t x)
  | 0, _ => rfl
  | t + 1, x => by
    have ih : Counting.history G.arcs (lead G) t = fun y => toFull t (history G t y) :=
      funext (history_bridge G t)
    show ((Counting.history G.arcs (lead G) t x, ∑ y, G.arcs (t + 1) x y,
        Counting.incoming (G.arcs (t + 1)) (Counting.history G.arcs (lead G) t) x) :
          Counting.FullHistory t × ℕ × Multiset (Counting.FullHistory t)) =
      (toFull t (history G t x), outdegree G (t + 1) x,
        (Counting.incoming (G.arcs (t + 1)) (history G t) x).map (toFull t))
    rw [Counting.incoming_map, ih]
    rfl
theorem admissible_bridge (G : NetworkModel n) (hG : Admissible G) :
    Counting.Admissible G.leaders.card G.arcs (lead G) where
  positive := Finset.card_pos.mpr hG.2.1
  leaders := by
    unfold Counting.leaderCount lead
    congr 1
    ext a
    simp
  connected := by
    intro t ht
    rw [← Counting.cutConnected_iff]
    intro S hne hproper
    have hpos := hG.2.2 t ht S hne hproper
    obtain ⟨u, hu, hsum⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
    obtain ⟨v, hv, hval⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    exact ⟨u, hu, v, (Finset.mem_sdiff.mp hv).2, Nat.pos_of_ne_zero hval⟩
theorem optimizedTime_eq (a b : ℕ) : Counting.TimingProtocol.optimizedTime a b = sharpTime a b := by
  unfold Counting.TimingProtocol.optimizedTime sharpTime
  rfl
def IsCanon (t : ℕ) (h : History t) (D : Vista) : Prop :=
  ∃ X : Vista, X.valid = true ∧ (X.node X.bottom).level = t ∧
    decodeNode X t X.bottom = toFull t h ∧ canonicalize X = D
theorem decode_cast {X Y : Vista} {L t : ℕ} (hL : L = t)
    (h : decodeNode Y L Y.bottom = decodeNode X L X.bottom) :
    decodeNode Y t Y.bottom = decodeNode X t X.bottom := by
  subst hL; exact h
theorem canonicalize_props (X : Vista) (hv : X.valid = true) (t : ℕ)
    (hl : (X.node X.bottom).level = t) :
    (canonicalize X).valid = true ∧ ((canonicalize X).node (canonicalize X).bottom).level = t ∧
      decodeNode (canonicalize X) t (canonicalize X).bottom = decodeNode X t X.bottom := by
  refine ⟨canonicalize_valid X hv, (canonicalize_bottom_level X hv).trans hl, ?_⟩
  have h := canonicalize_bottom_history X hv
  unfold Vista.denotes at h
  exact decode_cast hl h
theorem IsCanon.props {t : ℕ} {h : History t} {D : Vista} (hc : IsCanon t h D) :
    D.valid = true ∧ (D.node D.bottom).level = t ∧ decodeNode D t D.bottom = toFull t h := by
  obtain ⟨X, hv, hl, hd, rfl⟩ := hc
  obtain ⟨a, b, c⟩ := canonicalize_props X hv t hl
  exact ⟨a, b, c.trans hd⟩
theorem IsCanon.unique {t : ℕ} {h : History t} {D₁ D₂ : Vista} (h₁ : IsCanon t h D₁)
    (h₂ : IsCanon t h D₂) : D₁ = D₂ := by
  obtain ⟨X, hXv, hXl, hXd, rfl⟩ := h₁
  obtain ⟨Y, hYv, hYl, hYd, rfl⟩ := h₂
  exact canonicalize_eq_of_decode X Y hXv hYv t hXl hYl (hXd.trans hYd.symm)
theorem IsCanon.of_canonicalize {t : ℕ} {h : History t} (X : Vista) (hv : X.valid = true)
    (hl : ((canonicalize X).node (canonicalize X).bottom).level = t)
    (hd : decodeNode (canonicalize X) t (canonicalize X).bottom = toFull t h) :
    IsCanon t h (canonicalize X) := by
  have hXl : (X.node X.bottom).level = t := (canonicalize_bottom_level X hv).symm.trans hl
  exact ⟨X, hv, hXl, ((canonicalize_props X hv t hXl).2.2).symm.trans hd, rfl⟩
theorem update_canonical (old : Vista) (received : List (Vista × ℕ)) (d : ℕ) (next : Vista)
    (valid : old.valid = true)
    (receivedValid : ∀ m ∈ received, m.1.valid = true ∧ 0 < m.2 ∧
      (m.1.node m.1.bottom).level = (old.node old.bottom).level)
    (success : updateVista? old received d = some next) :
    ∃ X : Vista, X.valid = true ∧ canonicalize X = next := by
  have check : received.all (fun message => message.2 > 0 && message.1.valid &&
      (message.1.node message.1.bottom).level == (old.node old.bottom).level) = true := by
    apply List.all_eq_true.mpr
    intro message hm
    obtain ⟨messageValid, positive, level⟩ := receivedValid message hm
    simp only [messageValid, level, beq_self_eq_true, Bool.and_true,
      decide_eq_true_eq, positive]
  rw [updateVista_defined old received d valid check] at success
  exact ⟨_, rawUpdate_valid old received d valid receivedValid, Option.some.inj success⟩
theorem update_isCanon {t : ℕ} {h : History t} (old : Vista) (received : List (Vista × ℕ)) (d : ℕ)
    (next : Vista) (valid : old.valid = true)
    (receivedValid : ∀ m ∈ received, m.1.valid = true ∧ 0 < m.2 ∧
      (m.1.node m.1.bottom).level = (old.node old.bottom).level)
    (success : updateVista? old received d = some next)
    (hl : (next.node next.bottom).level = t) (hd : decodeNode next t next.bottom = toFull t h) :
    IsCanon t h next := by
  obtain ⟨X, hv, rfl⟩ := update_canonical old received d next valid receivedValid success
  exact IsCanon.of_canonicalize X hv hl hd
theorem canon_exists (G : NetworkModel n) : ∀ t (y : Fin n), ∃ D, IsCanon t (history G t y) D
  | 0, y => by
    refine ⟨canonicalize (initialVista (lead G y)), IsCanon.of_canonicalize _ (initialVista_valid _) ?_ ?_⟩
    · rw [canonicalize_bottom_level _ (initialVista_valid _)]
      simp [initialVista, Vista.node]
    · rw [(canonicalize_props _ (initialVista_valid _) 0 (by simp [initialVista, Vista.node])).2.2]
      rfl
  | t + 1, y => by
    have ih := fun z => canon_exists G t z
    let st : Fin n → Vista := fun z => Classical.choose (ih z)
    have hst : ∀ z, IsCanon t (history G t z) (st z) := fun z => Classical.choose_spec (ih z)
    obtain ⟨next, upd, nv, nl, nd⟩ := physical_vista_update G.arcs (lead G) t st
      (fun z => (hst z).props.1) (fun z => (hst z).props.2.1)
      (fun z => (hst z).props.2.2.trans (history_bridge G t z).symm) y
    refine ⟨next, update_isCanon (st y) _ _ next (hst y).props.1 ?_ upd nl
      (nd.trans (history_bridge G (t + 1) y))⟩
    exact physicalBundles_valid (G.arcs (t + 1)) st t (fun z => (hst z).props.1)
      (fun z => (hst z).props.2.1) y
instance countableHistory : ∀ t, Countable (History t)
  | 0 => (inferInstance : Countable Bool)
  | t + 1 => by
    haveI := countableHistory t
    exact (inferInstance : Countable (History t × ℕ × Multiset (History t)))
noncomputable def idx : VistaState → ℕ :=
  Classical.choose (Countable.exists_injective_nat VistaState)
theorem idx_injective : Function.Injective idx :=
  Classical.choose_spec (Countable.exists_injective_nat VistaState)
open Classical in
noncomputable def enc (s : VistaState) : List Bool :=
  if hc : ∃ D, IsCanon s.1 s.2 D then true :: Counting.Encoding.vista.encode (Classical.choose hc)
  else false :: List.replicate (idx s) true
theorem enc_of_canon {t : ℕ} {h : History t} {D : Vista} (hc : IsCanon t h D) :
    enc ⟨t, h⟩ = true :: Counting.Encoding.vista.encode D := by
  have hex : ∃ D, IsCanon t h D := ⟨D, hc⟩
  unfold enc
  rw [dif_pos hex]
  rw [IsCanon.unique (Classical.choose_spec hex) hc]
theorem enc_injective : Function.Injective enc := by
  rintro ⟨t, h⟩ ⟨t', h'⟩ heq
  by_cases hc : ∃ D, IsCanon t h D
  · obtain ⟨D, hD⟩ := hc
    by_cases hc' : ∃ D, IsCanon t' h' D
    · obtain ⟨D', hD'⟩ := hc'
      rw [enc_of_canon hD, enc_of_canon hD'] at heq
      have hDD : D = D' := Counting.Encoding.vista_injective (List.cons.inj heq).2
      subst hDD
      obtain ⟨_, hl, hd⟩ := hD.props
      obtain ⟨_, hl', hd'⟩ := hD'.props
      have htt : t = t' := hl.symm.trans hl'
      subst htt
      have := toFull_injective t (hd.symm.trans hd')
      subst this
      rfl
    · rw [enc_of_canon hD] at heq
      unfold enc at heq
      rw [dif_neg hc'] at heq
      simp at heq
  · by_cases hc' : ∃ D, IsCanon t' h' D
    · obtain ⟨D', hD'⟩ := hc'
      rw [enc_of_canon hD'] at heq
      unfold enc at heq
      rw [dif_neg hc] at heq
      simp at heq
    · unfold enc at heq
      rw [dif_neg hc, dif_neg hc'] at heq
      have := List.length_replicate (n := idx ⟨t, h⟩) (a := true)
      have hlen := congrArg List.length (List.cons.inj heq).2
      simp only [List.length_replicate] at hlen
      exact idx_injective hlen
end P3G
end AnonymousDirectedCounting.Exact
end
section
set_option autoImplicit false
namespace AnonymousDirectedCounting.Exact.ADCSim
open Counting.Machine
section Generic
variable {M : BinaryMachine}
def mvd : HeadMove → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1
@[simp] theorem mvd_left : mvd .left = -1 := rfl
@[simp] theorem mvd_stay : mvd .stay = 0 := rfl
@[simp] theorem mvd_right : mvd .right = 1 := rfl
theorem machineStep_eq (c : MachineConfig M) {q' : M.Q} {w : Option Bool} {mv : HeadMove}
    (h : M.δ c.state (c.tape c.head) = some (q', w, mv)) :
    machineStep M c = some ⟨q', Function.update c.tape c.head w, c.head + mvd mv⟩ := by
  cases mv <;> simp [machineStep, h, mvd, sub_eq_add_neg]
theorem machineSteps_add (a b : ℕ) (c : MachineConfig M) :
    machineSteps M (a + b) c = (machineSteps M a c).bind (machineSteps M b) := by
  induction a generalizing c with
  | zero => simp [machineSteps]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [machineSteps, ih, Option.bind_assoc]
def Reach (M : BinaryMachine) (c c' : MachineConfig M) (t : ℕ) : Prop :=
  machineSteps M t c = some c'
theorem Reach.zero (c : MachineConfig M) : Reach M c c 0 := rfl
theorem Reach.trans {c1 c2 c3 : MachineConfig M} {a b : ℕ} (h1 : Reach M c1 c2 a)
    (h2 : Reach M c2 c3 b) : Reach M c1 c3 (a + b) := by
  unfold Reach at *
  rw [machineSteps_add, h1]
  simpa using h2
theorem Reach.one {c c' : MachineConfig M} (h : machineStep M c = some c') : Reach M c c' 1 := by
  simp [Reach, machineSteps, h]
def RB (M : BinaryMachine) (c c' : MachineConfig M) (B : ℕ) : Prop :=
  ∃ t ≤ B, Reach M c c' t
theorem RB.of_reach {c c' : MachineConfig M} {t : ℕ} (h : Reach M c c' t) : RB M c c' t :=
  ⟨t, le_rfl, h⟩
theorem RB.refl (c : MachineConfig M) : RB M c c 0 := ⟨0, le_rfl, rfl⟩
theorem RB.trans {c1 c2 c3 : MachineConfig M} {a b : ℕ} (h1 : RB M c1 c2 a)
    (h2 : RB M c2 c3 b) : RB M c1 c3 (a + b) := by
  obtain ⟨t1, ht1, r1⟩ := h1
  obtain ⟨t2, ht2, r2⟩ := h2
  exact ⟨t1 + t2, by omega, r1.trans r2⟩
theorem RB.mono {c c' : MachineConfig M} {a b : ℕ} (h : RB M c c' a) (hab : a ≤ b) :
    RB M c c' b := by
  obtain ⟨t, ht, r⟩ := h
  exact ⟨t, le_trans ht hab, r⟩
theorem RB.cast {c c1 c2 : MachineConfig M} {a : ℕ} (h : RB M c c1 a) (e : c1 = c2) :
    RB M c c2 a := e ▸ h
theorem RB.iter (f : ℕ → MachineConfig M) (k : ℕ) :
    ∀ m : ℕ, (∀ i < m, RB M (f i) (f (i + 1)) k) → RB M (f 0) (f m) (m * k) := by
  intro m
  induction m with
  | zero => intro _; simpa using RB.refl (f 0)
  | succ m ih =>
    intro h
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h m (by omega)
    exact (h1.trans h2).mono (by rw [Nat.succ_mul])
theorem stepW {q q' : M.Q} {τ τ' : ℤ → Option Bool} {h h' : ℤ} {x w : Option Bool}
    {mv : HeadMove} (hx : τ h = x) (hδ : M.δ q x = some (q', w, mv))
    (hτ : τ' = Function.update τ h w) (hh : h' = h + mvd mv) :
    RB M ⟨q, τ, h⟩ ⟨q', τ', h'⟩ 1 := by
  refine RB.of_reach (Reach.one ?_)
  have := machineStep_eq (M := M) ⟨q, τ, h⟩ (q' := q') (w := w) (mv := mv) (by simpa [hx] using hδ)
  rw [this, hτ, hh]
theorem stepP {q q' : M.Q} {τ : ℤ → Option Bool} {h h' : ℤ} {x : Option Bool}
    {mv : HeadMove} (hx : τ h = x) (hδ : M.δ q x = some (q', x, mv)) (hh : h' = h + mvd mv) :
    RB M ⟨q, τ, h⟩ ⟨q', τ, h'⟩ 1 :=
  stepW hx hδ (by rw [← hx, Function.update_eq_self]) hh
theorem walk (q : M.Q) (τ : ℤ → Option Bool) (h : ℤ) (mv : HeadMove) (m : ℕ)
    (hδ : ∀ i : ℕ, i < m → M.δ q (τ (h + i * mvd mv)) = some (q, τ (h + i * mvd mv), mv)) :
    RB M ⟨q, τ, h⟩ ⟨q, τ, h + m * mvd mv⟩ m := by
  have := RB.iter (M := M) (fun i => ⟨q, τ, h + i * mvd mv⟩) 1 m (fun i hi =>
    stepP rfl (hδ i hi) (by push_cast; ring))
  simpa using this
theorem walkR (q : M.Q) (τ : ℤ → Option Bool) (h : ℤ) (m : ℕ)
    (hδ : ∀ i : ℕ, i < m → M.δ q (τ (h + i)) = some (q, τ (h + i), .right)) :
    RB M ⟨q, τ, h⟩ ⟨q, τ, h + m⟩ m := by
  have := walk q τ h .right m (fun i hi => by simpa using hδ i hi)
  simpa using this
theorem walkL (q : M.Q) (τ : ℤ → Option Bool) (h : ℤ) (m : ℕ)
    (hδ : ∀ i : ℕ, i < m → M.δ q (τ (h - i)) = some (q, τ (h - i), .left)) :
    RB M ⟨q, τ, h⟩ ⟨q, τ, h - m⟩ m := by
  have := walk q τ h .left m (fun i hi => by simpa [sub_eq_add_neg] using hδ i hi)
  simpa [sub_eq_add_neg] using this
end Generic
def e1 : Symbol → Option Bool
  | .blank => none
  | .zero => some false
  | .one => some true
  | .separator => some false
  | .mark => some true
def e2 : Symbol → Option Bool
  | .blank => none
  | .zero => none
  | .one => none
  | .separator => some false
  | .mark => some true
def dec : Option Bool → Option Bool → Symbol
  | none, _ => .blank
  | some false, none => .zero
  | some true, none => .one
  | some false, some _ => .separator
  | some true, some _ => .mark
@[simp] theorem dec_e (σ : Symbol) : dec (e1 σ) (e2 σ) = σ := by cases σ <;> rfl
@[simp] theorem e1_blank : e1 .blank = none := rfl
@[simp] theorem e2_blank : e2 .blank = none := rfl
@[simp] theorem e1_bit (b : Bool) : e1 (bitSymbol b) = some b := by cases b <;> rfl
@[simp] theorem e2_bit (b : Bool) : e2 (bitSymbol b) = none := by cases b <;> rfl
inductive Ph
  | E0 | SH1 | SH2 | SHG | BW | BW2 | FW | FW2 | FW3
  | SR1 | SR2 | SR3 | SW1 | SW2 | ML1 | ML2 | ML3 | ML4
  | CLa | CLb | CL | CS | CS2 | CS3 | CC1 | CC2 | CC0 | CW | CR
  | CEa | CEb | CE | CM | CN | CK | CT | CU | CV | HALT
  deriving DecidableEq
def Ph.all : List Ph :=
  [.E0, .SH1, .SH2, .SHG, .BW, .BW2, .FW, .FW2, .FW3,
   .SR1, .SR2, .SR3, .SW1, .SW2, .ML1, .ML2, .ML3, .ML4,
   .CLa, .CLb, .CL, .CS, .CS2, .CS3, .CC1, .CC2, .CC0, .CW, .CR,
   .CEa, .CEb, .CE, .CM, .CN, .CK, .CT, .CU, .CV, .HALT]
theorem Ph.mem_all (p : Ph) : p ∈ Ph.all := by
  cases p <;> simp [Ph.all]
instance : Finite Ph :=
  Finite.of_surjective (fun i : Fin Ph.all.length => Ph.all.get i) (fun p => by
    obtain ⟨i, hi⟩ := List.get_of_mem (Ph.mem_all p)
    exact ⟨i, hi⟩)
abbrev SQ (P : Program) : Type := Ph × Fin (P.states + 1) × Option Bool × Option Bool × Bool
def flagSet (f : Option Bool) : Option Bool := if f = none then some false else f
def δ (P : Program) : SQ P → Option Bool → Option (SQ P × Option Bool × HeadMove)
  | (.E0, q, a, b, f), none => some ((.FW, q, a, b, f), none, .left)
  | (.E0, q, a, b, f), some y => some ((.SH1, q, a, b, f), some y, .right)
  | (.SH1, q, _, b, f), x => some ((.SH2, q, x, b, f), none, .right)
  | (.SH2, q, a, _, f), y => some ((.SHG, q, a, y, f), some false, .right)
  | (.SHG, q, none, b, f), _ => some ((.BW, q, none, b, f), none, .left)
  | (.SHG, q, some c, b, f), z => some ((.SHG, q, b, z, f), some c, .right)
  | (.BW, q, a, b, f), none => some ((.BW2, q, a, b, f), none, .right)
  | (.BW, q, a, b, f), some y => some ((.BW, q, a, b, f), some y, .left)
  | (.BW2, q, a, b, f), x => some ((.E0, q, a, b, f), x, .right)
  | (.FW, _, _, _, _), none => some ((.SR1, 0, none, none, false), some true, .right)
  | (.FW, q, a, b, f), some y => some ((.FW2, q, a, b, f), some y, .left)
  | (.FW2, q, a, b, f), x => some ((.FW3, q, a, b, f), x, .left)
  | (.FW3, q, a, b, f), x => some ((.FW, q, a, b, f), x, .left)
  | (.SR1, q, _, b, f), x => some ((.SR2, q, x, b, f), x, .right)
  | (.SR2, q, a, _, f), y => some ((.SR3, q, a, y, f), y, .right)
  | (.SR3, q, a, b, f), x =>
      match P.code q (dec a b) with
      | none => some ((.CLa, q, none, none, false), flagSet x, .left)
      | some (q', .write σ) => some ((.SW1, q', e1 σ, e2 σ, f), flagSet x, .left)
      | some (q', .move .left) => some ((.ML1, q', a, b, f), flagSet x, .left)
      | some (q', .move .right) => some ((.SR1, q', a, b, f), flagSet x, .right)
  | (.SW1, q, a, b, f), _ => some ((.SW2, q, a, b, f), b, .left)
  | (.SW2, q, a, b, f), _ => some ((.SR1, q, a, b, f), a, .stay)
  | (.ML1, q, a, b, f), x => some ((.ML2, q, a, b, f), x, .left)
  | (.ML2, q, a, b, f), x => some ((.ML3, q, a, b, f), x, .left)
  | (.ML3, q, a, b, f), x => some ((.ML4, q, a, b, f), x, .left)
  | (.ML4, q, a, b, f), x => some ((.SR1, q, a, b, f), x, .left)
  | (.CLa, q, a, b, f), x => some ((.CLb, q, a, b, f), x, .left)
  | (.CLb, q, a, b, f), x => some ((.CL, q, a, b, f), x, .left)
  | (.CL, q, a, b, f), none => some ((.CS, q, a, b, f), none, .right)
  | (.CL, q, a, b, f), some y => some ((.CLa, q, a, b, f), some y, .left)
  | (.CS, q, a, b, f), none => some ((.CS2, q, a, b, f), none, .right)
  | (.CS, q, _, b, _), some y => some ((.CC1, q, some y, b, true), none, .right)
  | (.CS2, q, a, b, f), x => some ((.CS3, q, a, b, f), x, .right)
  | (.CS3, q, a, b, f), none => some ((.CEa, q, a, b, f), none, .left)
  | (.CS3, q, a, b, f), some y => some ((.CS, q, a, b, f), some y, .right)
  | (.CC1, q, a, b, f), x => some ((.CC2, q, a, b, f), x, .right)
  | (.CC2, q, a, b, f), none => some ((.CW, q, a, b, f), none, .right)
  | (.CC2, q, a, b, f), some y => some ((.CC0, q, a, b, f), some y, .right)
  | (.CC0, q, a, b, f), x => some ((.CC1, q, a, b, f), x, .right)
  | (.CW, q, a, b, f), none => some ((.CR, q, a, b, f), a, .left)
  | (.CW, q, a, b, f), some y => some ((.CW, q, a, b, f), some y, .right)
  | (.CR, q, a, b, f), none => some ((.CLa, q, a, b, f), none, .left)
  | (.CR, q, a, b, f), some y => some ((.CR, q, a, b, f), some y, .left)
  | (.CEa, q, a, b, f), x => some ((.CEb, q, a, b, f), x, .left)
  | (.CEb, q, a, b, f), x => some ((.CE, q, a, b, f), x, .left)
  | (.CE, q, a, b, f), none => some ((.CM, q, a, b, f), none, .right)
  | (.CE, q, a, b, f), some true => some ((.CEa, q, a, b, f), some true, .left)
  | (.CE, q, a, b, f), some false => some ((.CEa, q, a, b, f), none, .left)
  | (.CM, q, a, b, f), none => some ((.CM, q, a, b, f), none, .right)
  | (.CM, q, a, b, false), some _ => some ((.HALT, q, a, b, false), none, .stay)
  | (.CM, q, a, b, true), some y => some ((.CN, q, a, b, true), some y, .right)
  | (.CN, q, a, b, f), none => some ((.CN, q, a, b, f), none, .right)
  | (.CN, q, a, b, f), some y => some ((.CK, q, a, b, f), some y, .left)
  | (.CK, q, a, b, f), some _ => some ((.HALT, q, a, b, f), none, .stay)
  | (.CK, q, a, b, f), none => some ((.CT, q, a, b, f), none, .right)
  | (.CT, q, a, b, f), some y => some ((.CT, q, a, b, f), some y, .right)
  | (.CT, q, a, b, f), none => some ((.CU, q, a, b, f), none, .left)
  | (.CU, q, _, b, f), x => some ((.CV, q, x, b, f), none, .left)
  | (.CV, q, a, b, f), none => some ((.CK, q, a, b, f), a, .left)
  | (.CV, q, a, b, f), some y => some ((.CV, q, some y, b, f), a, .left)
  | (.HALT, _, _, _, _), _ => none
def simM (P : Program) : BinaryMachine where
  Q := SQ P
  start := (.E0, 0, none, none, false)
  δ := δ P
theorem simM_δ (P : Program) : (simM P).δ = δ P := rfl
end AnonymousDirectedCounting.Exact.ADCSim
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.longLine false
namespace AnonymousDirectedCounting.Exact.ADCSim
open Counting.Machine
def X (w : List Bool) (i : ℕ) : ℤ → Option Bool := fun p =>
  if p < 0 then none
  else if p < 3 * (i : ℤ) then
    (if p % 3 = 0 then w[(p / 3).toNat]? else if p % 3 = 1 then none else some false)
  else w[(p - 2 * i).toNat]?
theorem X_zero (w : List Bool) : X w 0 = tapeOf w := by
  funext p
  unfold X tapeOf
  by_cases hp : 0 ≤ p
  · rw [if_neg (by omega), if_neg (by push_cast; omega), if_pos hp]
    congr 2
    push_cast; omega
  · rw [if_pos (by omega), if_neg hp]
theorem X_neg (w : List Bool) (i : ℕ) (p : ℤ) (hp : p < 0) : X w i p = none := by
  unfold X; rw [if_pos hp]
theorem X_hi (w : List Bool) (i : ℕ) (p : ℤ) (hp : 3 * (i : ℤ) ≤ p) :
    X w i p = w[(p - 2 * i).toNat]? := by
  unfold X; rw [if_neg (by omega), if_neg (by omega)]
theorem X_b0 (w : List Bool) (i : ℕ) (k : ℤ) (h0 : 0 ≤ k) (hk : k < i) :
    X w i (3 * k) = w[k.toNat]? := by
  unfold X; rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]
  congr 2; omega
theorem X_b1 (w : List Bool) (i : ℕ) (k : ℤ) (h0 : 0 ≤ k) (hk : k < i) :
    X w i (3 * k + 1) = none := by
  unfold X; rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]
theorem X_b2 (w : List Bool) (i : ℕ) (k : ℤ) (h0 : 0 ≤ k) (hk : k < i) :
    X w i (3 * k + 2) = some false := by
  unfold X; rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]
theorem X_agree (w : List Bool) (i : ℕ) (p : ℤ) (hp : p < 3 * (i : ℤ)) :
    X w i p = X w (i + 1) p := by
  unfold X
  by_cases h0 : p < 0
  · rw [if_pos h0, if_pos h0]
  rw [if_neg h0, if_neg h0, if_pos hp, if_pos (show p < 3 * ((i + 1 : ℕ) : ℤ) by push_cast; omega)]
theorem getElem?_toNat (w : List Bool) (z : ℤ) (n : ℕ) (h : z = n) : w[z.toNat]? = w[n]? := by
  congr 1; omega
def Y (w : List Bool) (i r : ℕ) : ℤ → Option Bool := fun p =>
  if p < 3 * (i : ℤ) + 3 then X w (i + 1) p
  else if p - (3 * (i : ℤ) + 3) < r then w[(p - 2 * i - 2).toNat]?
  else w[(p - 2 * i).toNat]?
theorem Y_zero (w : List Bool) (i : ℕ) :
    Function.update (Function.update (X w i) (3 * (i : ℤ) + 1) none) (3 * (i : ℤ) + 2) (some false)
      = Y w i 0 := by
  funext p
  unfold Y
  by_cases h2 : p = 3 * (i : ℤ) + 2
  · subst h2
    rw [Function.update_self, if_pos (by omega)]
    rw [show (3 * (i : ℤ) + 2) = 3 * (i : ℤ) + 2 from rfl]
    have := X_b2 w (i + 1) i (by omega) (by push_cast; omega)
    rw [this]
  rw [Function.update_of_ne h2]
  by_cases h1 : p = 3 * (i : ℤ) + 1
  · subst h1
    rw [Function.update_self, if_pos (by omega), X_b1 w (i + 1) i (by omega) (by push_cast; omega)]
  rw [Function.update_of_ne h1]
  by_cases hlt : p < 3 * (i : ℤ) + 3
  · rw [if_pos hlt]
    by_cases hp : p < 0
    · rw [X_neg _ _ _ hp, X_neg _ _ _ hp]
    by_cases hp' : p < 3 * (i : ℤ)
    · exact X_agree w i p hp'
    · 
      have : p = 3 * (i : ℤ) := by omega
      subst this
      rw [X_hi _ _ _ le_rfl, X_b0 w (i + 1) i (by omega) (by push_cast; omega)]
      congr 1; omega
  · rw [if_neg hlt, if_neg (by push_cast; omega), X_hi _ _ _ (by omega)]
theorem Y_end (w : List Bool) (i : ℕ) (hi : i < w.length) :
    Y w i (w.length - i - 1) = X w (i + 1) := by
  funext p
  unfold Y
  by_cases hlt : p < 3 * (i : ℤ) + 3
  · rw [if_pos hlt]
  rw [if_neg hlt, X_hi _ _ _ (by push_cast; omega)]
  by_cases hr : p - (3 * (i : ℤ) + 3) < ((w.length - i - 1 : ℕ) : ℤ)
  · rw [if_pos hr]; congr 2; push_cast; omega
  · rw [if_neg hr, List.getElem?_eq_none (by omega), List.getElem?_eq_none (by push_cast; omega)]
theorem Y_step (w : List Bool) (i r : ℕ) (c : Option Bool) (hc : w[i + 1 + r]? = c) :
    Function.update (Y w i r) (3 * (i : ℤ) + 3 + r) c = Y w i (r + 1) := by
  funext p
  by_cases hp : p = 3 * (i : ℤ) + 3 + r
  · subst hp
    rw [Function.update_self]
    unfold Y
    rw [if_neg (by omega), if_pos (by push_cast; omega), ← hc]
    congr 1; omega
  rw [Function.update_of_ne hp]
  unfold Y
  by_cases hlt : p < 3 * (i : ℤ) + 3
  · rw [if_pos hlt, if_pos hlt]
  rw [if_neg hlt, if_neg hlt]
  by_cases hr : p - (3 * (i : ℤ) + 3) < r
  · rw [if_pos hr, if_pos (by push_cast; omega)]
  · rw [if_neg hr, if_neg (by push_cast; omega)]
theorem Y_at (w : List Bool) (i r : ℕ) : Y w i r (3 * (i : ℤ) + 3 + r) = w[i + 3 + r]? := by
  unfold Y
  rw [if_neg (by omega), if_neg (by omega)]
  congr 1; omega
variable (P : Program)
theorem expand_one (w : List Bool) (i : ℕ) (hi : i < w.length) (q : Fin (P.states + 1))
    (a b : Option Bool) (f : Bool) :
    ∃ a' b', RB (simM P) ⟨(Ph.E0, q, a, b, f), X w i, 3 * (i : ℤ)⟩
      ⟨(Ph.E0, q, a', b', f), X w (i + 1), 3 * ((i + 1 : ℕ) : ℤ)⟩ (2 * w.length + 7) := by
  obtain ⟨c, hc⟩ : ∃ c, w[i]? = some c := ⟨w[i], List.getElem?_eq_getElem hi⟩
  have s1 : RB (simM P) ⟨(Ph.E0, q, a, b, f), X w i, 3 * (i : ℤ)⟩
      ⟨(Ph.SH1, q, a, b, f), X w i, 3 * (i : ℤ) + 1⟩ 1 :=
    stepP (x := some c) (by rw [X_hi _ _ _ le_rfl, ← hc]; congr 1; omega) rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
  have s2 : RB (simM P) ⟨(Ph.SH1, q, a, b, f), X w i, 3 * (i : ℤ) + 1⟩
      ⟨(Ph.SH2, q, w[i + 1]?, b, f), Function.update (X w i) (3 * (i : ℤ) + 1) none,
        3 * (i : ℤ) + 2⟩ 1 := by
    refine stepW (x := w[i + 1]?) ?_ rfl rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
    rw [X_hi _ _ _ (by omega)]; congr 1; omega
  have s3 : RB (simM P) ⟨(Ph.SH2, q, w[i + 1]?, b, f),
        Function.update (X w i) (3 * (i : ℤ) + 1) none, 3 * (i : ℤ) + 2⟩
      ⟨(Ph.SHG, q, w[i + 1]?, w[i + 2]?, f), Y w i 0, 3 * (i : ℤ) + 3 + ((0 : ℕ) : ℤ)⟩ 1 := by
    refine stepW (x := w[i + 2]?) ?_ rfl (Y_zero w i).symm (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
    rw [Function.update_of_ne (by omega), X_hi _ _ _ (by omega)]; congr 1; omega
  set m := w.length - i - 1 with hm
  have loop := RB.iter (M := simM P)
    (fun r => ⟨(Ph.SHG, q, w[i + 1 + r]?, w[i + 2 + r]?, f), Y w i r, 3 * (i : ℤ) + 3 + r⟩) 1 m
    (fun r hr => by
      obtain ⟨c', hc'⟩ : ∃ c', w[i + 1 + r]? = some c' :=
        ⟨w[i + 1 + r], List.getElem?_eq_getElem (by omega)⟩
      have e1 : i + 1 + (r + 1) = i + 2 + r := by omega
      have e2 : i + 2 + (r + 1) = i + 3 + r := by omega
      refine stepW (x := w[i + 3 + r]?) (w := w[i + 1 + r]?) (mv := .right) (Y_at w i r) ?_
        (Y_step w i r _ rfl).symm (by simp only [mvd_right]; push_cast; ring)
      rw [e1, e2, hc']; rfl)
  simp only [Nat.add_zero] at loop
  have hL : w[i + 1 + m]? = none := List.getElem?_eq_none (by omega)
  rw [hL, Y_end w i hi] at loop
  have s4 : RB (simM P) ⟨(Ph.SHG, q, none, w[i + 2 + m]?, f), X w (i + 1), 3 * (i : ℤ) + 3 + m⟩
      ⟨(Ph.BW, q, none, w[i + 2 + m]?, f), X w (i + 1), 3 * (i : ℤ) + 2 + m⟩ 1 := by
    refine stepW (x := X w (i + 1) (3 * (i : ℤ) + 3 + m)) rfl rfl ?_ (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
    rw [eq_comm, Function.update_eq_self_iff, X_hi _ _ _ (by push_cast; omega)]
    exact (List.getElem?_eq_none (by omega)).symm
  have s5 := walkL (M := simM P) (Ph.BW, q, none, w[i + 2 + m]?, f) (X w (i + 1))
    (3 * (i : ℤ) + 2 + m) (m + 1) (fun t ht => by
      have hne : X w (i + 1) (3 * (i : ℤ) + 2 + m - t) ≠ none := by
        by_cases ht0 : t = m
        · rw [ht0, show 3 * (i : ℤ) + 2 + (m : ℕ) - (m : ℕ) = 3 * (i : ℤ) + 2 by ring,
            X_b2 w (i + 1) i (by omega) (by push_cast; omega)]
          simp
        · rw [X_hi _ _ _ (by push_cast; omega), List.getElem?_eq_getElem (by omega)]
          simp
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hne
      rw [hy]; rfl)
  have s6 : RB (simM P) ⟨(Ph.BW, q, none, w[i + 2 + m]?, f), X w (i + 1),
        3 * (i : ℤ) + 2 + m - ((m + 1 : ℕ) : ℤ)⟩
      ⟨(Ph.BW2, q, none, w[i + 2 + m]?, f), X w (i + 1), 3 * (i : ℤ) + 2⟩ 1 := by
    refine stepP (x := none) ?_ rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
    rw [show 3 * (i : ℤ) + 2 + m - ((m + 1 : ℕ) : ℤ) = 3 * i + 1 by push_cast; ring]
    exact X_b1 w (i + 1) i (by omega) (by push_cast; omega)
  have s7 : RB (simM P) ⟨(Ph.BW2, q, none, w[i + 2 + m]?, f), X w (i + 1), 3 * (i : ℤ) + 2⟩
      ⟨(Ph.E0, q, none, w[i + 2 + m]?, f), X w (i + 1), 3 * ((i + 1 : ℕ) : ℤ)⟩ 1 :=
    stepP (x := some false) (X_b2 w (i + 1) i (by omega) (by push_cast; omega)) rfl
      (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
  refine ⟨none, w[i + 2 + m]?, ?_⟩
  have := ((((((s1.trans s2).trans s3).trans loop).trans s4).trans s5).trans s6).trans s7
  exact this.mono (by omega)
theorem expand_all (w : List Bool) :
    ∀ i ≤ w.length, ∃ a b, RB (simM P) ⟨(Ph.E0, 0, none, none, false), tapeOf w, 0⟩
      ⟨(Ph.E0, 0, a, b, false), X w i, 3 * (i : ℤ)⟩ (i * (2 * w.length + 7)) := by
  intro i
  induction i with
  | zero => intro _; exact ⟨none, none, by simpa [X_zero] using RB.refl _⟩
  | succ i ih =>
    intro hi
    obtain ⟨a, b, h⟩ := ih (by omega)
    obtain ⟨a', b', h'⟩ := expand_one P w i (by omega) 0 a b false
    exact ⟨a', b', (h.trans h').mono (le_of_eq (by ring))⟩
def initTape (w : List Bool) : ℤ → Option Bool := Function.update (X w w.length) (-1) (some true)
theorem expand_flag (w : List Bool) :
    RB (simM P) ⟨(Ph.E0, 0, none, none, false), tapeOf w, 0⟩
      ⟨(Ph.SR1, 0, none, none, false), initTape w, 0⟩
      (w.length * (2 * w.length + 7) + 3 * w.length + 2) := by
  obtain ⟨a, b, h⟩ := expand_all P w w.length le_rfl
  set L := w.length
  have s1 : RB (simM P) ⟨(Ph.E0, 0, a, b, false), X w L, 3 * (L : ℤ)⟩
      ⟨(Ph.FW, 0, a, b, false), X w L, 3 * ((L : ℤ) - 1) + 2⟩ 1 := by
    refine stepP (x := none) ?_ rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
    rw [X_hi _ _ _ le_rfl]; exact List.getElem?_eq_none (by omega)
  have loop := RB.iter (M := simM P)
    (fun t => ⟨(Ph.FW, 0, a, b, false), X w L, 3 * ((L : ℤ) - 1 - t) + 2⟩) 3 L
    (fun t ht => by
      have e1 : RB (simM P) ⟨(Ph.FW, 0, a, b, false), X w L, 3 * ((L : ℤ) - 1 - t) + 2⟩
          ⟨(Ph.FW2, 0, a, b, false), X w L, 3 * ((L : ℤ) - 1 - t) + 1⟩ 1 :=
        stepP (x := some false) (X_b2 _ _ _ (by omega) (by omega)) rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
      have e2 : RB (simM P) ⟨(Ph.FW2, 0, a, b, false), X w L, 3 * ((L : ℤ) - 1 - t) + 1⟩
          ⟨(Ph.FW3, 0, a, b, false), X w L, 3 * ((L : ℤ) - 1 - t)⟩ 1 :=
        stepP rfl rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
      have e3 : RB (simM P) ⟨(Ph.FW3, 0, a, b, false), X w L, 3 * ((L : ℤ) - 1 - t)⟩
          ⟨(Ph.FW, 0, a, b, false), X w L, 3 * ((L : ℤ) - 1 - ((t + 1 : ℕ) : ℤ)) + 2⟩ 1 :=
        stepP rfl rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
      exact ((e1.trans e2).trans e3))
  simp only [Nat.cast_zero, sub_zero] at loop
  have s2 : RB (simM P) ⟨(Ph.FW, 0, a, b, false), X w L, 3 * ((L : ℤ) - 1 - L) + 2⟩
      ⟨(Ph.SR1, 0, none, none, false), initTape w, 0⟩ 1 := by
    refine stepW (x := none) (X_neg _ _ _ (by omega)) rfl ?_ (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
    unfold initTape; congr 1; ring
  exact (((h.trans s1).trans loop).trans s2).mono (by omega)
end AnonymousDirectedCounting.Exact.ADCSim
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.longLine false
namespace AnonymousDirectedCounting.Exact.ADCSim
open Counting.Machine
def fl (lo hi k : ℤ) : Option Bool :=
  if k = -1 then some true else if lo ≤ k ∧ k ≤ hi then some false else none
structure SimInv (τ : ℤ → Option Bool) (j : ℤ) (T : Turing.Tape Symbol) (lo hi : ℤ) : Prop where
  s1 : ∀ k : ℤ, τ (3 * k) = e1 (T.nth (k - j))
  s2 : ∀ k : ℤ, τ (3 * k + 1) = e2 (T.nth (k - j))
  s3 : ∀ k : ℤ, τ (3 * k + 2) = fl lo hi k
  lo_le : lo ≤ -1
  hi_ge : -1 ≤ hi
  j_lo : lo - 1 ≤ j
  j_hi : j ≤ hi + 1
  blank : ∀ k : ℤ, (k < lo ∨ hi < k) → T.nth (k - j) = Symbol.blank
def tnth (w : List Bool) (k : ℤ) : Symbol :=
  if 0 ≤ k then (w[k.toNat]?.map bitSymbol).getD Symbol.blank else Symbol.blank
theorem nth_mk₁_bits (w : List Bool) (k : ℤ) :
    (Turing.Tape.mk₁ (w.map bitSymbol)).nth k = tnth w k := by
  unfold tnth
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast]
    rw [if_pos (by omega)]
    simp only [Turing.Tape.mk₁, Turing.Tape.mk₂, Turing.Tape.mk'_nth_nat,
      Turing.ListBlank.nth_mk, Int.toNat_natCast]
    by_cases hn : n < w.length
    · rw [List.getI_eq_getElem _ (by simpa using hn), List.getElem?_eq_getElem hn]
      simp
    · rw [List.getI_eq_default _ (by simp; omega), List.getElem?_eq_none (by omega)]
      rfl
  | negSucc n =>
    rw [if_neg (by omega)]
    rfl
theorem e1_tnth (w : List Bool) (k : ℤ) : e1 (tnth w k) = if 0 ≤ k then w[k.toNat]? else none := by
  unfold tnth
  split_ifs
  · cases w[k.toNat]? <;> simp
  · rfl
theorem e2_tnth (w : List Bool) (k : ℤ) : e2 (tnth w k) = none := by
  unfold tnth
  split_ifs
  · cases w[k.toNat]? <;> simp
  · rfl
theorem tnth_blank (w : List Bool) (k : ℤ) (h : k < 0 ∨ (w.length : ℤ) ≤ k) :
    tnth w k = Symbol.blank := by
  unfold tnth
  split_ifs with h0
  · rw [List.getElem?_eq_none (by omega)]; rfl
  · rfl
theorem simInv_init (w : List Bool) :
    SimInv (initTape w) 0 (Turing.Tape.mk₁ (w.map bitSymbol)) (-1) ((w.length : ℤ) - 1) where
  s1 k := by
    unfold initTape
    rw [Function.update_of_ne (by omega), sub_zero, nth_mk₁_bits, e1_tnth]
    by_cases hk : k < 0
    · rw [X_neg _ _ _ (by omega), if_neg (by omega)]
    by_cases hk' : k < w.length
    · rw [X_b0 _ _ _ (by omega) hk', if_pos (by omega)]
    · rw [X_hi _ _ _ (by omega), if_pos (by omega), List.getElem?_eq_none (by omega),
        List.getElem?_eq_none (by omega)]
  s2 k := by
    unfold initTape
    rw [Function.update_of_ne (by omega), sub_zero, nth_mk₁_bits, e2_tnth]
    by_cases hk : k < 0
    · rw [X_neg _ _ _ (by omega)]
    by_cases hk' : k < w.length
    · rw [X_b1 _ _ _ (by omega) hk']
    · rw [X_hi _ _ _ (by omega), List.getElem?_eq_none (by omega)]
  s3 k := by
    unfold initTape fl
    by_cases hk1 : k = -1
    · subst hk1; rw [if_pos rfl]; norm_num
    rw [Function.update_of_ne (by omega), if_neg hk1]
    by_cases hk : k < 0
    · rw [X_neg _ _ _ (by omega), if_neg (by omega)]
    by_cases hk' : k < w.length
    · rw [X_b2 _ _ _ (by omega) hk', if_pos (by omega)]
    · rw [X_hi _ _ _ (by omega), if_neg (by omega), List.getElem?_eq_none (by omega)]
  lo_le := le_rfl
  hi_ge := by omega
  j_lo := by omega
  j_hi := by omega
  blank k hk := by
    rw [sub_zero, nth_mk₁_bits]
    exact tnth_blank w k (by omega)
theorem fl_update (lo hi j : ℤ) (h1 : lo - 1 ≤ j) (h2 : j ≤ hi + 1) (k : ℤ) :
    fl (min lo j) (max hi j) k = if k = j then flagSet (fl lo hi j) else fl lo hi k := by
  unfold fl flagSet
  by_cases hkj : k = j
  · subst hkj
    rw [if_pos rfl]
    by_cases hm : k = -1
    · simp [hm]
    · rw [if_neg hm, if_neg hm, if_pos (by omega)]
      split_ifs <;> simp_all
  · rw [if_neg hkj]
    by_cases hm : k = -1
    · simp [hm]
    · rw [if_neg hm, if_neg hm]
      by_cases hin : lo ≤ k ∧ k ≤ hi
      · rw [if_pos hin, if_pos (by omega)]
      · rw [if_neg hin, if_neg (by omega)]
theorem SimInv.flag {τ : ℤ → Option Bool} {j : ℤ} {T : Turing.Tape Symbol} {lo hi : ℤ}
    (H : SimInv τ j T lo hi) :
    SimInv (Function.update τ (3 * j + 2) (flagSet (τ (3 * j + 2)))) j T (min lo j) (max hi j) where
  s1 k := by rw [Function.update_of_ne (by omega), H.s1]
  s2 k := by rw [Function.update_of_ne (by omega), H.s2]
  s3 k := by
    rw [fl_update lo hi j H.j_lo H.j_hi, H.s3]
    by_cases hk : k = j
    · subst hk; rw [Function.update_self, if_pos rfl]
    · rw [Function.update_of_ne (by omega), if_neg hk, H.s3]
  lo_le := by have := H.lo_le; omega
  hi_ge := by have := H.hi_ge; omega
  j_lo := by omega
  j_hi := by omega
  blank k hk := H.blank k (by omega)
theorem SimInv.moveR {τ : ℤ → Option Bool} {j : ℤ} {T : Turing.Tape Symbol} {lo hi : ℤ}
    (H : SimInv τ j T lo hi) (hl : lo ≤ j) (hh : j ≤ hi) :
    SimInv τ (j + 1) (T.move Turing.Dir.right) lo hi where
  s1 k := by rw [H.s1, Turing.Tape.move_right_nth]; congr 2; ring
  s2 k := by rw [H.s2, Turing.Tape.move_right_nth]; congr 2; ring
  s3 := H.s3
  lo_le := H.lo_le
  hi_ge := H.hi_ge
  j_lo := by omega
  j_hi := by omega
  blank k hk := by rw [Turing.Tape.move_right_nth, show k - (j + 1) + 1 = k - j by ring]; exact H.blank k hk
theorem SimInv.moveL {τ : ℤ → Option Bool} {j : ℤ} {T : Turing.Tape Symbol} {lo hi : ℤ}
    (H : SimInv τ j T lo hi) (hl : lo ≤ j) (hh : j ≤ hi) :
    SimInv τ (j - 1) (T.move Turing.Dir.left) lo hi where
  s1 k := by rw [H.s1, Turing.Tape.move_left_nth]; congr 2; ring
  s2 k := by rw [H.s2, Turing.Tape.move_left_nth]; congr 2; ring
  s3 := H.s3
  lo_le := H.lo_le
  hi_ge := H.hi_ge
  j_lo := by omega
  j_hi := by omega
  blank k hk := by rw [Turing.Tape.move_left_nth, show k - (j - 1) - 1 = k - j by ring]; exact H.blank k hk
theorem SimInv.write {τ : ℤ → Option Bool} {j : ℤ} {T : Turing.Tape Symbol} {lo hi : ℤ}
    (H : SimInv τ j T lo hi) (hl : lo ≤ j) (hh : j ≤ hi) (σ : Symbol) :
    SimInv (Function.update (Function.update τ (3 * j + 1) (e2 σ)) (3 * j) (e1 σ)) j
      (T.write σ) lo hi where
  s1 k := by
    rw [Turing.Tape.write_nth]
    by_cases hk : k = j
    · subst hk; rw [Function.update_self, if_pos (by ring)]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), H.s1,
        if_neg (by omega)]
  s2 k := by
    rw [Turing.Tape.write_nth]
    by_cases hk : k = j
    · subst hk; rw [Function.update_of_ne (by omega), Function.update_self, if_pos (by ring)]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), H.s2,
        if_neg (by omega)]
  s3 k := by
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), H.s3]
  lo_le := H.lo_le
  hi_ge := H.hi_ge
  j_lo := H.j_lo
  j_hi := H.j_hi
  blank k hk := by
    rw [Turing.Tape.write_nth, if_neg (by omega)]; exact H.blank k hk
variable (P : Program)
def SRel (c : Config P) (pc : MachineConfig (simM P)) (lo hi : ℤ) : Prop :=
  ∃ (j : ℤ) (a b : Option Bool) (τ : ℤ → Option Bool),
    pc = ⟨(Ph.SR1, c.control, a, b, false), τ, 3 * j⟩ ∧ SimInv τ j c.tape.denotes lo hi
theorem sim_read (q : Fin (P.states + 1)) (a b : Option Bool) (τ : ℤ → Option Bool) (j : ℤ)
    (T : Turing.Tape Symbol) (lo hi : ℤ) (H : SimInv τ j T lo hi) :
    RB (simM P) ⟨(Ph.SR1, q, a, b, false), τ, 3 * j⟩
      ⟨(Ph.SR3, q, e1 (T.nth 0), e2 (T.nth 0), false), τ, 3 * j + 2⟩ 2 := by
  have h1 : RB (simM P) ⟨(Ph.SR1, q, a, b, false), τ, 3 * j⟩
      ⟨(Ph.SR2, q, e1 (T.nth 0), b, false), τ, 3 * j + 1⟩ 1 :=
    stepP (x := e1 (T.nth 0)) (by rw [H.s1, sub_self]) rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
  have h2 : RB (simM P) ⟨(Ph.SR2, q, e1 (T.nth 0), b, false), τ, 3 * j + 1⟩
      ⟨(Ph.SR3, q, e1 (T.nth 0), e2 (T.nth 0), false), τ, 3 * j + 2⟩ 1 :=
    stepP (x := e2 (T.nth 0)) (by rw [H.s2, sub_self]) rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
  exact h1.trans h2
theorem sim_step (c c' : Config P) (pc : MachineConfig (simM P)) (lo hi : ℤ)
    (hR : SRel P c pc lo hi) (hs : step P c = some c') :
    ∃ pc' lo' hi', RB (simM P) pc pc' 7 ∧ SRel P c' pc' lo' hi' ∧
      lo - 1 ≤ lo' ∧ lo' ≤ lo ∧ hi ≤ hi' ∧ hi' ≤ hi + 1 := by
  obtain ⟨j, a, b, τ, rfl, H⟩ := hR
  set T := c.tape.denotes with hT
  have hhead : c.tape.head = T.nth 0 := rfl
  have r1 := sim_read P c.control a b τ j T lo hi H
  have HF := H.flag
  set τ1 := Function.update τ (3 * j + 2) (flagSet (τ (3 * j + 2))) with hτ1
  have hlo1 : min lo j ≤ j := min_le_right _ _
  have hhi1 : j ≤ max hi j := le_max_right _ _
  unfold step at hs
  rw [hhead] at hs
  cases hcode : P.code c.control (T.nth 0) with
  | none => rw [hcode] at hs; simp at hs
  | some r =>
    obtain ⟨q', act⟩ := r
    have hcode' : P.code c.control T.head = some (q', act) := hcode
    rw [hcode] at hs
    simp only [Option.map_some, Option.some.injEq] at hs
    subst hs
    cases act with
    | move d =>
      cases d with
      | left =>
        have r2 : RB (simM P) ⟨(Ph.SR3, c.control, e1 (T.nth 0), e2 (T.nth 0), false), τ, 3 * j + 2⟩
            ⟨(Ph.ML1, q', e1 (T.nth 0), e2 (T.nth 0), false), τ1, 3 * j + 1⟩ 1 :=
          stepW (mv := .left) rfl (by simp [simM, δ, hcode']) rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
        have m1 : RB (simM P) ⟨(Ph.ML1, q', e1 (T.nth 0), e2 (T.nth 0), false), τ1, 3 * j + 1⟩
            ⟨(Ph.ML2, q', e1 (T.nth 0), e2 (T.nth 0), false), τ1, 3 * j⟩ 1 :=
          stepP rfl rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
        have m2 : RB (simM P) ⟨(Ph.ML2, q', e1 (T.nth 0), e2 (T.nth 0), false), τ1, 3 * j⟩
            ⟨(Ph.ML3, q', e1 (T.nth 0), e2 (T.nth 0), false), τ1, 3 * j - 1⟩ 1 :=
          stepP rfl rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
        have m3 : RB (simM P) ⟨(Ph.ML3, q', e1 (T.nth 0), e2 (T.nth 0), false), τ1, 3 * j - 1⟩
            ⟨(Ph.ML4, q', e1 (T.nth 0), e2 (T.nth 0), false), τ1, 3 * j - 2⟩ 1 :=
          stepP rfl rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
        have m4 : RB (simM P) ⟨(Ph.ML4, q', e1 (T.nth 0), e2 (T.nth 0), false), τ1, 3 * j - 2⟩
            ⟨(Ph.SR1, q', e1 (T.nth 0), e2 (T.nth 0), false), τ1, 3 * (j - 1)⟩ 1 :=
          stepP rfl rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
        refine ⟨_, min lo j, max hi j, ((((r1.trans r2).trans m1).trans m2).trans m3).trans m4 |>.mono (by norm_num),
          ⟨j - 1, _, _, τ1, rfl, ?_⟩, by have := H.j_lo; omega, min_le_left _ _, le_max_left _ _,
          by have := H.j_hi; omega⟩
        simp only [Tape.denotes_move]
        exact HF.moveL hlo1 hhi1
      | right =>
        have r2 : RB (simM P) ⟨(Ph.SR3, c.control, e1 (T.nth 0), e2 (T.nth 0), false), τ, 3 * j + 2⟩
            ⟨(Ph.SR1, q', e1 (T.nth 0), e2 (T.nth 0), false), τ1, 3 * (j + 1)⟩ 1 :=
          stepW (mv := .right) rfl (by simp [simM, δ, hcode']) rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
        refine ⟨_, min lo j, max hi j, (r1.trans r2).mono (by norm_num),
          ⟨j + 1, _, _, τ1, rfl, ?_⟩, by have := H.j_lo; omega, min_le_left _ _, le_max_left _ _,
          by have := H.j_hi; omega⟩
        simp only [Tape.denotes_move]
        exact HF.moveR hlo1 hhi1
    | write σ =>
      have r2 : RB (simM P) ⟨(Ph.SR3, c.control, e1 (T.nth 0), e2 (T.nth 0), false), τ, 3 * j + 2⟩
          ⟨(Ph.SW1, q', e1 σ, e2 σ, false), τ1, 3 * j + 1⟩ 1 :=
        stepW (mv := .left) rfl (by simp [simM, δ, hcode']) rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
      have r3 : RB (simM P) ⟨(Ph.SW1, q', e1 σ, e2 σ, false), τ1, 3 * j + 1⟩
          ⟨(Ph.SW2, q', e1 σ, e2 σ, false), Function.update τ1 (3 * j + 1) (e2 σ), 3 * j⟩ 1 :=
        stepW rfl rfl rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
      have r4 : RB (simM P) ⟨(Ph.SW2, q', e1 σ, e2 σ, false), Function.update τ1 (3 * j + 1) (e2 σ), 3 * j⟩
          ⟨(Ph.SR1, q', e1 σ, e2 σ, false),
            Function.update (Function.update τ1 (3 * j + 1) (e2 σ)) (3 * j) (e1 σ), 3 * j⟩ 1 :=
        stepW rfl rfl rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
      refine ⟨_, min lo j, max hi j, (((r1.trans r2).trans r3).trans r4).mono (by norm_num),
        ⟨j, _, _, _, rfl, ?_⟩, by have := H.j_lo; omega, min_le_left _ _, le_max_left _ _,
        by have := H.j_hi; omega⟩
      simp only [Tape.denotes_write]
      exact HF.write hlo1 hhi1 σ
theorem sim_halt (c : Config P) (pc : MachineConfig (simM P)) (lo hi : ℤ)
    (hR : SRel P c pc lo hi) (hs : step P c = none) :
    ∃ τ j lo' hi', RB (simM P) pc ⟨(Ph.CLa, c.control, none, none, false), τ, 3 * j + 1⟩ 3 ∧
      SimInv τ j c.tape.denotes lo' hi' ∧ lo' ≤ j ∧ j ≤ hi' ∧
      lo - 1 ≤ lo' ∧ lo' ≤ lo ∧ hi ≤ hi' ∧ hi' ≤ hi + 1 := by
  obtain ⟨j, a, b, τ, rfl, H⟩ := hR
  set T := c.tape.denotes with hT
  have hhead : c.tape.head = T.nth 0 := rfl
  have r1 := sim_read P c.control a b τ j T lo hi H
  unfold step at hs
  rw [hhead] at hs
  have hcode : P.code c.control (T.nth 0) = none := by
    cases h : P.code c.control (T.nth 0)
    · rfl
    · rw [h] at hs; simp at hs
  have hcode' : P.code c.control T.head = none := hcode
  have r2 : RB (simM P) ⟨(Ph.SR3, c.control, e1 (T.nth 0), e2 (T.nth 0), false), τ, 3 * j + 2⟩
      ⟨(Ph.CLa, c.control, none, none, false),
        Function.update τ (3 * j + 2) (flagSet (τ (3 * j + 2))), 3 * j + 1⟩ 1 :=
    stepW (mv := .left) rfl (by simp [simM, δ, hcode']) rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
  exact ⟨_, j, min lo j, max hi j, (r1.trans r2).mono (by norm_num), H.flag, min_le_right _ _,
    le_max_right _ _, by have := H.j_lo; omega, min_le_left _ _, le_max_left _ _,
    by have := H.j_hi; omega⟩
theorem sim_run (t : ℕ) : ∀ (c cfg : Config P) (pc : MachineConfig (simM P)) (lo hi : ℤ),
    SRel P c pc lo hi → run (step P) t c = some cfg →
    ∃ pc' lo' hi', RB (simM P) pc pc' (7 * t) ∧ SRel P cfg pc' lo' hi' ∧
      lo - t ≤ lo' ∧ lo' ≤ lo ∧ hi ≤ hi' ∧ hi' ≤ hi + t := by
  induction t with
  | zero =>
    intro c cfg pc lo hi hR hrun
    simp only [run, Option.some.injEq] at hrun
    subst hrun
    exact ⟨pc, lo, hi, RB.refl _, hR, by simp, le_rfl, le_rfl, by simp⟩
  | succ t ih =>
    intro c cfg pc lo hi hR hrun
    simp only [run] at hrun
    cases hs : step P c with
    | none => rw [hs] at hrun; simp at hrun
    | some c' =>
      rw [hs, Option.bind_some] at hrun
      obtain ⟨pc1, lo1, hi1, h1, hR1, b1, b2, b3, b4⟩ := sim_step P c c' pc lo hi hR hs
      obtain ⟨pc2, lo2, hi2, h2, hR2, b5, b6, b7, b8⟩ := ih c' cfg pc1 lo1 hi1 hR1 hrun
      refine ⟨pc2, lo2, hi2, (h1.trans h2).mono (by ring_nf; omega), hR2, ?_, ?_, ?_, ?_⟩ <;>
        push_cast <;> omega
end AnonymousDirectedCounting.Exact.ADCSim
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.longLine false
namespace AnonymousDirectedCounting.Exact.ADCSim
open Counting.Machine
def CTg (hi j : ℤ) (out : List Bool) (c : ℕ) (F : ℤ → Option Bool) : ℤ → Option Bool := fun p =>
  if 3 * hi + 6 ≤ p then (if p - (3 * hi + 6) < c then out[(p - (3 * hi + 6)).toNat]? else none)
  else if p % 3 = 0 then (if j + c ≤ p / 3 then out[(p / 3 - j).toNat]? else none)
  else if p % 3 = 1 then none
  else F (p / 3)
section CT
variable (hi j : ℤ) (out : List Bool) (c : ℕ) (F : ℤ → Option Bool)
theorem CTg_b0 (k : ℤ) (hk : k ≤ hi + 1) :
    CTg hi j out c F (3 * k) = if j + c ≤ k then out[(k - j).toNat]? else none := by
  unfold CTg
  rw [if_neg (by omega), if_pos (by omega), show 3 * k / 3 = k by omega]
theorem CTg_b1 (k : ℤ) (hk : k ≤ hi + 1) : CTg hi j out c F (3 * k + 1) = none := by
  unfold CTg
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
theorem CTg_b2 (k : ℤ) (hk : k ≤ hi + 1) : CTg hi j out c F (3 * k + 2) = F k := by
  unfold CTg
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show (3 * k + 2) / 3 = k by omega]
theorem CTg_hi (m : ℕ) :
    CTg hi j out c F (3 * hi + 6 + m) = if m < c then out[m]? else none := by
  unfold CTg
  rw [if_pos (by omega)]
  by_cases hm : m < c
  · rw [if_pos (by omega), if_pos hm]; congr 1; omega
  · rw [if_neg (by omega), if_neg hm]
end CT
theorem fl_ne_none (lo hi k : ℤ) (h1 : lo ≤ k) (h2 : k ≤ hi) : fl lo hi k ≠ none := by
  unfold fl; split_ifs <;> simp_all
theorem fl_out (lo hi k : ℤ) (hk : k ≠ -1) (h : k < lo ∨ hi < k) : fl lo hi k = none := by
  unfold fl; rw [if_neg hk, if_neg (by omega)]
theorem tape_ext3 (τ σ : ℤ → Option Bool)
    (h : ∀ k : ℤ, τ (3 * k) = σ (3 * k) ∧ τ (3 * k + 1) = σ (3 * k + 1) ∧ τ (3 * k + 2) = σ (3 * k + 2)) :
    τ = σ := by
  funext p
  obtain ⟨h0, h1, h2⟩ := h (p / 3)
  have : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases this with hp | hp | hp
  · rw [show p = 3 * (p / 3) by omega]; exact h0
  · rw [show p = 3 * (p / 3) + 1 by omega]; exact h1
  · rw [show p = 3 * (p / 3) + 2 by omega]; exact h2
theorem halt_tape (τ : ℤ → Option Bool) (j lo hi : ℤ) (out : List Bool)
    (H : SimInv τ j (Turing.Tape.mk₁ (out.map bitSymbol)) lo hi) (hj1 : lo ≤ j) (hj2 : j ≤ hi) :
    j + out.length ≤ hi + 1 ∧ τ = CTg hi j out 0 (fl lo hi) := by
  have hn : j + out.length ≤ hi + 1 := by
    by_contra hcon
    have := H.blank (j + out.length - 1) (Or.inr (by omega))
    rw [nth_mk₁_bits] at this
    unfold tnth at this
    rw [if_pos (by omega), List.getElem?_eq_getElem (by omega)] at this
    simp at this
  refine ⟨hn, tape_ext3 _ _ (fun k => ?_)⟩
  by_cases hk : k ≤ hi + 1
  · refine ⟨?_, ?_, ?_⟩
    · rw [H.s1, nth_mk₁_bits, e1_tnth, CTg_b0 _ _ _ _ _ k hk]
      by_cases h : j ≤ k
      · rw [if_pos (by omega), if_pos (by push_cast; omega)]
      · rw [if_neg (by omega), if_neg (by push_cast; omega)]
    · rw [H.s2, nth_mk₁_bits, e2_tnth, CTg_b1 _ _ _ _ _ k hk]
    · rw [H.s3, CTg_b2 _ _ _ _ _ k hk]
  · have hc : ∀ r : ℤ, 0 ≤ r → r < 3 → CTg hi j out 0 (fl lo hi) (3 * k + r) = none := by
      intro r h0 h3
      unfold CTg
      rw [if_pos (by omega), if_neg (by push_cast; omega)]
    refine ⟨?_, ?_, ?_⟩
    · rw [H.s1, nth_mk₁_bits, tnth_blank _ _ (by omega)]
      have := hc 0 le_rfl (by norm_num); simp only [add_zero] at this; rw [this]; rfl
    · rw [H.s2, nth_mk₁_bits, e2_tnth, hc 1 (by norm_num) (by norm_num)]
    · rw [H.s3, hc 2 (by norm_num) (by norm_num), fl_out _ _ _ (by have := H.hi_ge; omega) (by omega)]
variable (P : Program)
theorem cl_walk (q : Fin (P.states + 1)) (a b : Option Bool) (f : Bool) (τ : ℤ → Option Bool)
    (lo K : ℤ) (hK : lo - 1 ≤ K)
    (hfl : ∀ k, lo ≤ k → k ≤ K → τ (3 * k + 2) ≠ none) (hend : τ (3 * (lo - 1) + 2) = none) :
    RB (simM P) ⟨(Ph.CL, q, a, b, f), τ, 3 * K + 2⟩ ⟨(Ph.CS, q, a, b, f), τ, 3 * lo⟩
      (3 * (K - lo + 1).toNat + 1) := by
  set m := (K - lo + 1).toNat with hm
  have loop := RB.iter (M := simM P) (fun t => ⟨(Ph.CL, q, a, b, f), τ, 3 * (K - t) + 2⟩) 3 m
    (fun t ht => by
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp (hfl (K - t) (by omega) (by omega))
      have e1 : RB (simM P) ⟨(Ph.CL, q, a, b, f), τ, 3 * (K - t) + 2⟩
          ⟨(Ph.CLa, q, a, b, f), τ, 3 * (K - t) + 1⟩ 1 := stepP (x := some y) hy rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
      have e2 : RB (simM P) ⟨(Ph.CLa, q, a, b, f), τ, 3 * (K - t) + 1⟩
          ⟨(Ph.CLb, q, a, b, f), τ, 3 * (K - t)⟩ 1 := stepP rfl rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
      have e3 : RB (simM P) ⟨(Ph.CLb, q, a, b, f), τ, 3 * (K - t)⟩
          ⟨(Ph.CL, q, a, b, f), τ, 3 * (K - ((t + 1 : ℕ) : ℤ)) + 2⟩ 1 := stepP rfl rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
      exact (e1.trans e2).trans e3)
  simp only [Nat.cast_zero, sub_zero] at loop
  have e4 : RB (simM P) ⟨(Ph.CL, q, a, b, f), τ, 3 * (K - m) + 2⟩ ⟨(Ph.CS, q, a, b, f), τ, 3 * lo⟩ 1 :=
    stepP (x := none) (by rw [show 3 * (K - m) + 2 = 3 * (lo - 1) + 2 by omega]; exact hend) rfl
      (by simp only [mvd_right]; omega)
  exact (loop.trans e4).mono (by omega)
theorem cs_scan (q : Fin (P.states + 1)) (a b : Option Bool) (f : Bool) (τ : ℤ → Option Bool)
    (lo E : ℤ) (hE : lo ≤ E)
    (hfl : ∀ k, lo ≤ k → k < E → τ (3 * k + 2) ≠ none) (hs : ∀ k, lo ≤ k → k < E → τ (3 * k) = none) :
    RB (simM P) ⟨(Ph.CS, q, a, b, f), τ, 3 * lo⟩ ⟨(Ph.CS, q, a, b, f), τ, 3 * E⟩ (3 * (E - lo).toNat) := by
  set m := (E - lo).toNat with hm
  have loop := RB.iter (M := simM P) (fun t => ⟨(Ph.CS, q, a, b, f), τ, 3 * (lo + t)⟩) 3 m
    (fun t ht => by
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp (hfl (lo + t) (by omega) (by omega))
      have e1 : RB (simM P) ⟨(Ph.CS, q, a, b, f), τ, 3 * (lo + t)⟩
          ⟨(Ph.CS2, q, a, b, f), τ, 3 * (lo + t) + 1⟩ 1 :=
        stepP (x := none) (hs _ (by omega) (by omega)) rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
      have e2 : RB (simM P) ⟨(Ph.CS2, q, a, b, f), τ, 3 * (lo + t) + 1⟩
          ⟨(Ph.CS3, q, a, b, f), τ, 3 * (lo + t) + 2⟩ 1 := stepP rfl rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
      have e3 : RB (simM P) ⟨(Ph.CS3, q, a, b, f), τ, 3 * (lo + t) + 2⟩
          ⟨(Ph.CS, q, a, b, f), τ, 3 * (lo + ((t + 1 : ℕ) : ℤ))⟩ 1 := stepP (x := some y) hy rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
      exact (e1.trans e2).trans e3)
  simp only [Nat.cast_zero, add_zero] at loop
  exact (loop.cast (by congr 1; omega)).mono (by omega)
theorem cc_walk (q : Fin (P.states + 1)) (a b : Option Bool) (f : Bool) (τ : ℤ → Option Bool)
    (k hi : ℤ) (hk : k ≤ hi + 1)
    (hfl : ∀ k', k ≤ k' → k' ≤ hi → τ (3 * k' + 2) ≠ none) (hend : τ (3 * (hi + 1) + 2) = none) :
    RB (simM P) ⟨(Ph.CC1, q, a, b, f), τ, 3 * k + 1⟩ ⟨(Ph.CW, q, a, b, f), τ, 3 * hi + 6⟩
      (3 * (hi + 1 - k).toNat + 2) := by
  set m := (hi + 1 - k).toNat with hm
  have loop := RB.iter (M := simM P) (fun t => ⟨(Ph.CC1, q, a, b, f), τ, 3 * (k + t) + 1⟩) 3 m
    (fun t ht => by
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp (hfl (k + t) (by omega) (by omega))
      have e1 : RB (simM P) ⟨(Ph.CC1, q, a, b, f), τ, 3 * (k + t) + 1⟩
          ⟨(Ph.CC2, q, a, b, f), τ, 3 * (k + t) + 2⟩ 1 := stepP rfl rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
      have e2 : RB (simM P) ⟨(Ph.CC2, q, a, b, f), τ, 3 * (k + t) + 2⟩
          ⟨(Ph.CC0, q, a, b, f), τ, 3 * (k + t) + 3⟩ 1 := stepP (x := some y) hy rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
      have e3 : RB (simM P) ⟨(Ph.CC0, q, a, b, f), τ, 3 * (k + t) + 3⟩
          ⟨(Ph.CC1, q, a, b, f), τ, 3 * (k + ((t + 1 : ℕ) : ℤ)) + 1⟩ 1 := stepP rfl rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
      exact (e1.trans e2).trans e3)
  simp only [Nat.cast_zero, add_zero] at loop
  have e4 : RB (simM P) ⟨(Ph.CC1, q, a, b, f), τ, 3 * (k + m) + 1⟩
      ⟨(Ph.CC2, q, a, b, f), τ, 3 * (hi + 1) + 2⟩ 1 := stepP rfl rfl (by simp only [mvd_right]; omega)
  have e5 : RB (simM P) ⟨(Ph.CC2, q, a, b, f), τ, 3 * (hi + 1) + 2⟩
      ⟨(Ph.CW, q, a, b, f), τ, 3 * hi + 6⟩ 1 := stepP (x := none) hend rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
  exact ((loop.trans e4).trans e5).mono (by omega)
theorem cw_write (q : Fin (P.states + 1)) (a b : Option Bool) (f : Bool) (τ : ℤ → Option Bool)
    (base : ℤ) (c : ℕ) (hne : ∀ m : ℕ, m < c → τ (base + m) ≠ none) (hend : τ (base + c) = none) :
    RB (simM P) ⟨(Ph.CW, q, a, b, f), τ, base⟩
      ⟨(Ph.CR, q, a, b, f), Function.update τ (base + c) a, base + c - 1⟩ (c + 1) := by
  have w := walkR (M := simM P) (Ph.CW, q, a, b, f) τ base c (fun i hi => by
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp (hne i hi)
    rw [hy]; rfl)
  have e : RB (simM P) ⟨(Ph.CW, q, a, b, f), τ, base + c⟩
      ⟨(Ph.CR, q, a, b, f), Function.update τ (base + c) a, base + c - 1⟩ 1 :=
    stepW (x := none) hend rfl rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
  exact w.trans e
theorem cr_back (q : Fin (P.states + 1)) (a b : Option Bool) (f : Bool) (τ : ℤ → Option Bool)
    (base : ℤ) (c : ℕ) (hne : ∀ m : ℕ, m < c → τ (base + m) ≠ none) (hend : τ (base - 1) = none) :
    RB (simM P) ⟨(Ph.CR, q, a, b, f), τ, base + c - 1⟩ ⟨(Ph.CL, q, a, b, f), τ, base - 4⟩ (c + 3) := by
  have w := walkL (M := simM P) (Ph.CR, q, a, b, f) τ (base + c - 1) c (fun i hi => by
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp
      (show τ (base + c - 1 - i) ≠ none by
        have := hne (c - 1 - i) (by omega)
        rwa [show base + ((c - 1 - i : ℕ) : ℤ) = base + c - 1 - i by push_cast [Nat.sub_sub]; omega] at this)
    rw [hy]; rfl)
  have e1 : RB (simM P) ⟨(Ph.CR, q, a, b, f), τ, base + c - 1 - c⟩
      ⟨(Ph.CLa, q, a, b, f), τ, base - 2⟩ 1 :=
    stepP (x := none) (by rw [show base + c - 1 - c = base - 1 by ring]; exact hend) rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
  have e2 : RB (simM P) ⟨(Ph.CLa, q, a, b, f), τ, base - 2⟩ ⟨(Ph.CLb, q, a, b, f), τ, base - 3⟩ 1 :=
    stepP rfl rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
  have e3 : RB (simM P) ⟨(Ph.CLb, q, a, b, f), τ, base - 3⟩ ⟨(Ph.CL, q, a, b, f), τ, base - 4⟩ 1 :=
    stepP rfl rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
  exact (((w.trans e1).trans e2).trans e3)
theorem CTg_copy_step (hi j : ℤ) (out : List Bool) (c : ℕ) (F : ℤ → Option Bool) (hj : j + c ≤ hi) :
    Function.update (Function.update (CTg hi j out c F) (3 * (j + c)) none) (3 * hi + 6 + c) out[c]?
      = CTg hi j out (c + 1) F := by
  funext p
  by_cases h1 : p = 3 * hi + 6 + c
  · subst h1; rw [Function.update_self, CTg_hi, if_pos (by omega)]
  rw [Function.update_of_ne h1]
  by_cases h2 : p = 3 * (j + c)
  · subst h2; rw [Function.update_self, CTg_b0 _ _ _ _ _ _ (by omega), if_neg (by push_cast; omega)]
  rw [Function.update_of_ne h2]
  unfold CTg
  by_cases h3 : 3 * hi + 6 ≤ p
  · rw [if_pos h3, if_pos h3]
    by_cases h4 : p - (3 * hi + 6) < c
    · rw [if_pos h4, if_pos (by push_cast; omega)]
    · rw [if_neg h4, if_neg (by push_cast; omega)]
  · rw [if_neg h3, if_neg h3]
    by_cases h5 : p % 3 = 0
    · rw [if_pos h5, if_pos h5]
      by_cases h6 : j + c ≤ p / 3
      · rw [if_pos h6, if_pos (by push_cast; omega)]
      · rw [if_neg h6, if_neg (by push_cast; omega)]
    · rw [if_neg h5, if_neg h5]
theorem copy_iter (q : Fin (P.states + 1)) (a b : Option Bool) (f : Bool)
    (lo hi j : ℤ) (out : List Bool) (hlo : lo ≤ -1) (hhi : -1 ≤ hi) (hj1 : lo ≤ j)
    (hn : j + out.length ≤ hi + 1) (c : ℕ) (hc : c < out.length) (K : ℤ) (hK1 : lo - 1 ≤ K)
    (hK2 : K ≤ hi) :
    ∃ a', RB (simM P) ⟨(Ph.CL, q, a, b, f), CTg hi j out c (fl lo hi), 3 * K + 2⟩
      ⟨(Ph.CL, q, a', b, true), CTg hi j out (c + 1) (fl lo hi), 3 * hi + 2⟩
      (9 * (hi - lo + 2).toNat + 2 * c + 12) := by
  set τ := CTg hi j out c (fl lo hi) with hτ
  have hflag : ∀ k, k ≤ hi + 1 → τ (3 * k + 2) = fl lo hi k := fun k hk => CTg_b2 _ _ _ _ _ k hk
  have r1 := cl_walk P q a b f τ lo K hK1
    (fun k h1 h2 => by rw [hflag k (by omega)]; exact fl_ne_none _ _ _ h1 (by omega))
    (by rw [hflag _ (by omega)]; exact fl_out _ _ _ (by omega) (by omega))
  have r2 := cs_scan P q a b f τ lo (j + c) (by omega)
    (fun k h1 h2 => by rw [hflag k (by omega)]; exact fl_ne_none _ _ _ h1 (by omega))
    (fun k h1 h2 => by rw [hτ, CTg_b0 _ _ _ _ _ k (by omega), if_neg (by omega)])
  have hbit : τ (3 * (j + c)) = some out[c] := by
    rw [hτ, CTg_b0 _ _ _ _ _ _ (by omega), if_pos le_rfl, ← List.getElem?_eq_getElem hc]
    congr 1; omega
  set τ' := Function.update τ (3 * (j + c)) none with hτ'
  have r3 : RB (simM P) ⟨(Ph.CS, q, a, b, f), τ, 3 * (j + c)⟩
      ⟨(Ph.CC1, q, some out[c], b, true), τ', 3 * (j + c) + 1⟩ 1 := stepW hbit rfl rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
  have hflag' : ∀ k, k ≤ hi + 1 → τ' (3 * k + 2) = fl lo hi k := fun k hk => by
    rw [hτ', Function.update_of_ne (by omega), hflag k hk]
  have r4 := cc_walk P q (some out[c]) b true τ' (j + c) hi (by omega)
    (fun k h1 h2 => by rw [hflag' k (by omega)]; exact fl_ne_none _ _ _ (by omega) h2)
    (by rw [hflag' _ le_rfl]; exact fl_out _ _ _ (by omega) (by omega))
  have hcp : ∀ m : ℕ, τ' (3 * hi + 6 + m) = if m < c then out[m]? else none := fun m => by
    rw [hτ', Function.update_of_ne (by omega), hτ, CTg_hi]
  have r5 := cw_write P q (some out[c]) b true τ' (3 * hi + 6) c
    (fun m hm => by rw [hcp, if_pos hm, List.getElem?_eq_getElem (by omega)]; simp)
    (by rw [hcp, if_neg (lt_irrefl _)])
  have hτ'' : Function.update τ' (3 * hi + 6 + c) (some out[c]) = CTg hi j out (c + 1) (fl lo hi) := by
    rw [← List.getElem?_eq_getElem hc, hτ', hτ, CTg_copy_step _ _ _ _ _ (by omega)]
  rw [hτ''] at r5
  have r6 := cr_back P q (some out[c]) b true (CTg hi j out (c + 1) (fl lo hi)) (3 * hi + 6) c
    (fun m hm => by rw [CTg_hi, if_pos (by omega), List.getElem?_eq_getElem (by omega)]; simp)
    (by
      rw [show 3 * hi + 6 - 1 = 3 * (hi + 1) + 2 by ring, CTg_b2 _ _ _ _ _ _ le_rfl]
      exact fl_out _ _ _ (by omega) (by omega))
  refine ⟨some out[c], (((((r1.trans r2).trans r3).trans r4).trans r5).trans r6).cast ?_ |>.mono ?_⟩
  · congr 1; ring
  · omega
theorem copy_all (q : Fin (P.states + 1)) (lo hi j : ℤ) (out : List Bool) (hlo : lo ≤ -1)
    (hhi : -1 ≤ hi) (hj1 : lo ≤ j) (hj2 : j ≤ hi) (hn : j + out.length ≤ hi + 1) :
    ∀ c ≤ out.length, ∃ a K, lo - 1 ≤ K ∧ K ≤ hi ∧
      RB (simM P) ⟨(Ph.CL, q, none, none, false), CTg hi j out 0 (fl lo hi), 3 * (j - 1) + 2⟩
        ⟨(Ph.CL, q, a, none, decide (0 < c)), CTg hi j out c (fl lo hi), 3 * K + 2⟩
        (c * (9 * (hi - lo + 2).toNat + 2 * out.length + 12)) := by
  intro c
  induction c with
  | zero => intro _; exact ⟨none, j - 1, by omega, by omega, by simpa using RB.refl _⟩
  | succ c ih =>
    intro hc
    obtain ⟨a, K, hK1, hK2, h⟩ := ih (by omega)
    obtain ⟨a', h'⟩ := copy_iter P q a none (decide (0 < c)) lo hi j out hlo hhi hj1 hn c (by omega)
      K hK1 hK2
    refine ⟨a', hi, by omega, le_rfl, ?_⟩
    have := (h.trans h').mono (show c * (9 * (hi - lo + 2).toNat + 2 * out.length + 12) +
      (9 * (hi - lo + 2).toNat + 2 * c + 12) ≤ (c + 1) * (9 * (hi - lo + 2).toNat + 2 * out.length + 12) by
        nlinarith)
    simpa using this
theorem copy_end (q : Fin (P.states + 1)) (a b : Option Bool) (f : Bool)
    (lo hi j : ℤ) (out : List Bool) (hlo : lo ≤ -1) (hhi : -1 ≤ hi)
    (hn : j + out.length ≤ hi + 1) (K : ℤ) (hK1 : lo - 1 ≤ K) (hK2 : K ≤ hi) :
    RB (simM P) ⟨(Ph.CL, q, a, b, f), CTg hi j out out.length (fl lo hi), 3 * K + 2⟩
      ⟨(Ph.CE, q, a, b, f), CTg hi j out out.length (fl lo hi), 3 * hi + 2⟩
      (6 * (hi - lo + 2).toNat + 8) := by
  set τ := CTg hi j out out.length (fl lo hi) with hτ
  have hflag : ∀ k, k ≤ hi + 1 → τ (3 * k + 2) = fl lo hi k := fun k hk => CTg_b2 _ _ _ _ _ k hk
  have hs : ∀ k, k ≤ hi + 1 → τ (3 * k) = none := fun k hk => by
    rw [hτ, CTg_b0 _ _ _ _ _ k hk]
    split_ifs
    · exact List.getElem?_eq_none (by omega)
    · rfl
  have r1 := cl_walk P q a b f τ lo K hK1
    (fun k h1 h2 => by rw [hflag k (by omega)]; exact fl_ne_none _ _ _ h1 (by omega))
    (by rw [hflag _ (by omega)]; exact fl_out _ _ _ (by omega) (by omega))
  have r2 := cs_scan P q a b f τ lo (hi + 1) (by omega)
    (fun k h1 h2 => by rw [hflag k (by omega)]; exact fl_ne_none _ _ _ h1 (by omega))
    (fun k h1 h2 => hs k (by omega))
  have hend : τ (3 * (hi + 1) + 2) = none := by
    rw [hflag _ le_rfl]; exact fl_out _ _ _ (by omega) (by omega)
  have e1 : RB (simM P) ⟨(Ph.CS, q, a, b, f), τ, 3 * (hi + 1)⟩ ⟨(Ph.CS2, q, a, b, f), τ, 3 * (hi + 1) + 1⟩ 1 :=
    stepP (x := none) (hs _ le_rfl) rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
  have e2 : RB (simM P) ⟨(Ph.CS2, q, a, b, f), τ, 3 * (hi + 1) + 1⟩
      ⟨(Ph.CS3, q, a, b, f), τ, 3 * (hi + 1) + 2⟩ 1 := stepP rfl rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
  have e3 : RB (simM P) ⟨(Ph.CS3, q, a, b, f), τ, 3 * (hi + 1) + 2⟩
      ⟨(Ph.CEa, q, a, b, f), τ, 3 * hi + 4⟩ 1 := stepP (x := none) hend rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
  have e4 : RB (simM P) ⟨(Ph.CEa, q, a, b, f), τ, 3 * hi + 4⟩ ⟨(Ph.CEb, q, a, b, f), τ, 3 * hi + 3⟩ 1 :=
    stepP rfl rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
  have e5 : RB (simM P) ⟨(Ph.CEb, q, a, b, f), τ, 3 * hi + 3⟩ ⟨(Ph.CE, q, a, b, f), τ, 3 * hi + 2⟩ 1 :=
    stepP rfl rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
  exact ((((((r1.trans r2).trans e1).trans e2).trans e3).trans e4).trans e5).mono (by omega)
end AnonymousDirectedCounting.Exact.ADCSim
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.style.longLine false
namespace AnonymousDirectedCounting.Exact.ADCSim
open Counting.Machine
theorem CTg_flag_update (hi j : ℤ) (out : List Bool) (c : ℕ) (F : ℤ → Option Bool) (k : ℤ)
    (hk : k ≤ hi + 1) (v : Option Bool) :
    Function.update (CTg hi j out c F) (3 * k + 2) v = CTg hi j out c (Function.update F k v) := by
  funext p
  by_cases hp : p = 3 * k + 2
  · subst hp; rw [Function.update_self, CTg_b2 _ _ _ _ _ _ hk, Function.update_self]
  rw [Function.update_of_ne hp]
  unfold CTg
  by_cases h3 : 3 * hi + 6 ≤ p
  · rw [if_pos h3, if_pos h3]
  rw [if_neg h3, if_neg h3]
  by_cases h5 : p % 3 = 0
  · rw [if_pos h5, if_pos h5]
  rw [if_neg h5, if_neg h5]
  by_cases h6 : p % 3 = 1
  · rw [if_pos h6, if_pos h6]
  rw [if_neg h6, if_neg h6, Function.update_of_ne (by omega)]
theorem fl_dec (lo k : ℤ) (hk : k ≠ -1) : Function.update (fl lo k) k none = fl lo (k - 1) := by
  funext k'
  by_cases h : k' = k
  · subst h; rw [Function.update_self]; unfold fl; rw [if_neg hk, if_neg (by omega)]
  rw [Function.update_of_ne h]
  unfold fl
  by_cases h1 : k' = -1
  · rw [if_pos h1, if_pos h1]
  rw [if_neg h1, if_neg h1]
  by_cases h2 : lo ≤ k' ∧ k' ≤ k
  · rw [if_pos h2, if_pos (by omega)]
  · rw [if_neg h2, if_neg (by omega)]
theorem fl_m1 (lo : ℤ) : fl lo (-1) = fl lo (-1 - 1) := by
  funext k'
  unfold fl
  by_cases h1 : k' = -1
  · rw [if_pos h1, if_pos h1]
  rw [if_neg h1, if_neg h1]
  by_cases h2 : lo ≤ k' ∧ k' ≤ -1
  · rw [if_pos h2, if_pos (by omega)]
  · rw [if_neg h2, if_neg (by omega)]
def ST (out : List Bool) (s : ℤ) : ℤ → Option Bool := fun p =>
  if p = -1 then some true else if s ≤ p ∧ p < s + out.length then out[(p - s).toNat]? else none
theorem erased_tape (lo hi j : ℤ) (out : List Bool) (hlo : lo ≤ -1) (hhi : -1 ≤ hi)
    (hn : j + out.length ≤ hi + 1) :
    CTg hi j out out.length (fl lo (lo - 1)) = ST out (3 * hi + 6) := by
  funext p
  unfold CTg ST
  by_cases h3 : 3 * hi + 6 ≤ p
  · rw [if_pos h3, if_neg (show ¬ (p = -1) by omega)]
    by_cases h4 : p - (3 * hi + 6) < out.length
    · rw [if_pos h4, if_pos (show 3 * hi + 6 ≤ p ∧ p < 3 * hi + 6 + out.length by omega)]
    · rw [if_neg h4, if_neg (show ¬ (3 * hi + 6 ≤ p ∧ p < 3 * hi + 6 + out.length) by omega)]
  rw [if_neg h3]
  by_cases h5 : p % 3 = 0
  · rw [if_pos h5, if_neg (show ¬ (p = -1) by omega),
      if_neg (show ¬ (3 * hi + 6 ≤ p ∧ p < 3 * hi + 6 + out.length) by omega)]
    split_ifs
    · exact List.getElem?_eq_none (by omega)
    · rfl
  rw [if_neg h5]
  by_cases h6 : p % 3 = 1
  · rw [if_pos h6, if_neg (show ¬ (p = -1) by omega),
      if_neg (show ¬ (3 * hi + 6 ≤ p ∧ p < 3 * hi + 6 + out.length) by omega)]
  rw [if_neg h6]
  unfold fl
  by_cases h7 : p = -1
  · rw [if_pos h7, if_pos (show p / 3 = -1 by omega)]
  · rw [if_neg h7, if_neg (show ¬ (p / 3 = -1) by omega),
      if_neg (show ¬ (lo ≤ p / 3 ∧ p / 3 ≤ lo - 1) by omega),
      if_neg (show ¬ (3 * hi + 6 ≤ p ∧ p < 3 * hi + 6 + out.length) by omega)]
variable (P : Program)
theorem erase_all (q : Fin (P.states + 1)) (a b : Option Bool) (f : Bool)
    (lo hi j : ℤ) (out : List Bool) (hlo : lo ≤ -1) (hhi : -1 ≤ hi) :
    RB (simM P) ⟨(Ph.CE, q, a, b, f), CTg hi j out out.length (fl lo hi), 3 * hi + 2⟩
      ⟨(Ph.CM, q, a, b, f), CTg hi j out out.length (fl lo (lo - 1)), 3 * lo⟩
      (3 * (hi - lo + 1).toNat + 1) := by
  set n := out.length
  set m := (hi - lo + 1).toNat with hm
  have loop := RB.iter (M := simM P)
    (fun t => ⟨(Ph.CE, q, a, b, f), CTg hi j out n (fl lo (hi - t)), 3 * (hi - t) + 2⟩) 3 m
    (fun t ht => by
      have hval := CTg_b2 hi j out n (fl lo (hi - t)) (hi - t) (by omega)
      have e23 : ∀ τ : ℤ → Option Bool, RB (simM P) ⟨(Ph.CEa, q, a, b, f), τ, 3 * (hi - t) + 1⟩
          ⟨(Ph.CE, q, a, b, f), τ, 3 * (hi - ((t + 1 : ℕ) : ℤ)) + 2⟩ 2 := fun τ =>
        (stepP (h' := 3 * (hi - t)) rfl rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)).trans (stepP rfl rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring))
      by_cases hk : hi - t = -1
      · have hv : fl lo (hi - t) (hi - t) = some true := by unfold fl; rw [if_pos hk]
        rw [hv] at hval
        have e1 : RB (simM P) ⟨(Ph.CE, q, a, b, f), CTg hi j out n (fl lo (hi - t)), 3 * (hi - t) + 2⟩
            ⟨(Ph.CEa, q, a, b, f), CTg hi j out n (fl lo (hi - t)), 3 * (hi - t) + 1⟩ 1 :=
          stepP (x := some true) hval rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
        refine (e1.trans (e23 _)).cast ?_
        have : hi - ((t + 1 : ℕ) : ℤ) = -1 - 1 := by push_cast; omega
        rw [this, ← fl_m1, hk]
      · have hv : fl lo (hi - t) (hi - t) = some false := by
          unfold fl; rw [if_neg hk, if_pos (by omega)]
        rw [hv] at hval
        have e1 : RB (simM P) ⟨(Ph.CE, q, a, b, f), CTg hi j out n (fl lo (hi - t)), 3 * (hi - t) + 2⟩
            ⟨(Ph.CEa, q, a, b, f), CTg hi j out n (fl lo (hi - t - 1)), 3 * (hi - t) + 1⟩ 1 :=
          stepW (x := some false) hval rfl
            (by rw [CTg_flag_update _ _ _ _ _ _ (by omega), fl_dec _ _ hk]) (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
        refine (e1.trans (e23 _)).cast ?_
        congr 3; push_cast; ring)
  simp only [Nat.cast_zero, sub_zero] at loop
  have hend : CTg hi j out n (fl lo (hi - m)) (3 * (hi - m) + 2) = none := by
    rw [CTg_b2 _ _ _ _ _ _ (by omega)]
    unfold fl; rw [if_neg (by omega), if_neg (by omega)]
  have e : RB (simM P) ⟨(Ph.CE, q, a, b, f), CTg hi j out n (fl lo (hi - m)), 3 * (hi - m) + 2⟩
      ⟨(Ph.CM, q, a, b, f), CTg hi j out n (fl lo (lo - 1)), 3 * lo⟩ 1 := by
    refine (stepP (x := none) hend rfl (h' := 3 * lo) (by simp only [mvd_right]; omega)).cast ?_
    rw [show hi - (m : ℤ) = lo - 1 by omega]
  exact (loop.trans e).mono (by omega)
theorem ST_none (out : List Bool) (s p : ℤ) (hp : p ≠ -1) (h : p < s ∨ s + out.length ≤ p) :
    ST out s p = none := by
  unfold ST; rw [if_neg hp, if_neg (by omega)]
theorem ST_word (out : List Bool) (s : ℤ) (i : ℕ) (hi : i < out.length) (hs : 0 ≤ s) :
    ST out s (s + i) = some out[i] := by
  unfold ST; rw [if_neg (by omega), if_pos (by omega), ← List.getElem?_eq_getElem hi]; congr 1; omega
theorem cm_walk (q : Fin (P.states + 1)) (a b : Option Bool) (f : Bool) (out : List Bool)
    (lo s : ℤ) (hlo : lo ≤ -1) (hs : 0 ≤ s) :
    RB (simM P) ⟨(Ph.CM, q, a, b, f), ST out s, 3 * lo⟩ ⟨(Ph.CM, q, a, b, f), ST out s, -1⟩
      ((-1 - 3 * lo).toNat) := by
  have := walkR (M := simM P) (Ph.CM, q, a, b, f) (ST out s) (3 * lo) ((-1 - 3 * lo).toNat)
    (fun i hi => by rw [ST_none _ _ _ (by omega) (by omega)]; rfl)
  exact this.cast (by congr 1; omega)
theorem cn_walk (q : Fin (P.states + 1)) (a b : Option Bool) (f : Bool) (out : List Bool)
    (s : ℤ) (hs : 0 ≤ s) (hn : 0 < out.length) :
    RB (simM P) ⟨(Ph.CN, q, a, b, f), ST out s, 0⟩ ⟨(Ph.CK, q, a, b, f), ST out s, s - 1⟩
      (s.toNat + 1) := by
  have w := walkR (M := simM P) (Ph.CN, q, a, b, f) (ST out s) 0 s.toNat
    (fun i hi => by rw [ST_none _ _ _ (by omega) (by omega)]; rfl)
  have e : RB (simM P) ⟨(Ph.CN, q, a, b, f), ST out s, 0 + (s.toNat : ℤ)⟩
      ⟨(Ph.CK, q, a, b, f), ST out s, s - 1⟩ 1 :=
    stepP (x := some out[0]) (by
      have := ST_word out s 0 hn hs
      rw [show (0 : ℤ) + (s.toNat : ℤ) = s + ((0 : ℕ) : ℤ) by omega]; exact this) rfl
      (by simp only [mvd_left]; omega)
  exact w.trans e
def WT (out : List Bool) (s : ℤ) (t : ℕ) : ℤ → Option Bool := fun p =>
  if p = -1 then some true
  else if s ≤ p ∧ p < s + out.length - 1 - t then out[(p - s).toNat]?
  else if s + out.length - 1 - t ≤ p ∧ p < s + out.length - 1 then out[(p - s + 1).toNat]?
  else none
theorem ST_at (out : List Bool) (s p : ℤ) (h1 : s ≤ p) (h2 : p < s + out.length) (hs : 0 ≤ s) :
    ST out s p = out[(p - s).toNat]? := by
  unfold ST; rw [if_neg (by omega), if_pos ⟨h1, h2⟩]
theorem WT_zero (out : List Bool) (s : ℤ) (hs : 0 ≤ s) (hn : 0 < out.length) :
    Function.update (ST out s) (s + out.length - 1) none = WT out s 0 := by
  funext p
  simp only [Function.update_apply]
  unfold WT ST
  split_ifs <;> (first | rfl | (exfalso; omega) | (congr 1; omega) | (exact List.getElem?_eq_none (by omega)) | (exact (List.getElem?_eq_none (by omega)).symm))
theorem WT_step (out : List Bool) (s : ℤ) (t : ℕ) (hs : 0 ≤ s) (ht : t + 2 ≤ out.length) :
    Function.update (WT out s t) (s + out.length - 2 - t) out[(out.length - 1 - t : ℕ)]? = WT out s (t + 1) := by
  funext p
  simp only [Function.update_apply]
  unfold WT
  split_ifs <;> (first | rfl | (exfalso; omega) | (congr 1; omega) | (exact List.getElem?_eq_none (by omega)) | (exact (List.getElem?_eq_none (by omega)).symm))
theorem WT_end (out : List Bool) (s : ℤ) (hs : 1 ≤ s) (hn : 0 < out.length) :
    Function.update (WT out s (out.length - 1)) (s - 1) out[0]? = ST out (s - 1) := by
  funext p
  simp only [Function.update_apply]
  unfold WT ST
  split_ifs <;> (first | rfl | (exfalso; omega) | (congr 1; omega) | (exact List.getElem?_eq_none (by omega)) | (exact (List.getElem?_eq_none (by omega)).symm))
theorem ST_nil_halt (s : ℤ) : Function.update (ST [] s) (-1) none = tapeOf [] := by
  funext p
  simp only [Function.update_apply]
  unfold ST tapeOf
  split_ifs <;> simp_all
theorem ST_zero_halt (out : List Bool) : Function.update (ST out 0) (-1) none = tapeOf out := by
  funext p
  simp only [Function.update_apply]
  unfold ST tapeOf
  split_ifs <;> (first | rfl | (exfalso; omega) | (congr 1; omega) | (exact List.getElem?_eq_none (by omega)) | (exact (List.getElem?_eq_none (by omega)).symm))
theorem shift_pass (q : Fin (P.states + 1)) (a b : Option Bool) (f : Bool) (out : List Bool)
    (s : ℤ) (hs : 1 ≤ s) (hn : 0 < out.length) :
    ∃ a', RB (simM P) ⟨(Ph.CK, q, a, b, f), ST out s, s - 1⟩
      ⟨(Ph.CK, q, a', b, f), ST out (s - 1), s - 2⟩ (2 * out.length + 3) := by
  set n := out.length with hnn
  have e1 : RB (simM P) ⟨(Ph.CK, q, a, b, f), ST out s, s - 1⟩ ⟨(Ph.CT, q, a, b, f), ST out s, s⟩ 1 :=
    stepP (x := none) (ST_none _ _ _ (by omega) (by omega)) rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
  have w := walkR (M := simM P) (Ph.CT, q, a, b, f) (ST out s) s n (fun i hi => by
    rw [ST_word _ _ _ hi (by omega)]; rfl)
  have e2 : RB (simM P) ⟨(Ph.CT, q, a, b, f), ST out s, s + n⟩ ⟨(Ph.CU, q, a, b, f), ST out s, s + n - 1⟩ 1 :=
    stepP (x := none) (ST_none _ _ _ (by omega) (by omega)) rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
  have e3 : RB (simM P) ⟨(Ph.CU, q, a, b, f), ST out s, s + n - 1⟩
      ⟨(Ph.CV, q, out[(n - 1 - 0 : ℕ)]?, b, f), WT out s 0, s + n - 2 - ((0 : ℕ) : ℤ)⟩ 1 :=
    stepW (x := out[(n - 1 - 0 : ℕ)]?) (by rw [ST_at _ _ _ (by omega) (by omega) (by omega)]; congr 1; omega)
      rfl (WT_zero out s (by omega) hn).symm (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
  have loop := RB.iter (M := simM P)
    (fun t => ⟨(Ph.CV, q, out[(n - 1 - t : ℕ)]?, b, f), WT out s t, s + n - 2 - t⟩) 1 (n - 1)
    (fun t ht => by
      have hval : WT out s t (s + n - 2 - t) = out[(n - 2 - t : ℕ)]? := by
        unfold WT
        rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega
      obtain ⟨y, hy⟩ : ∃ y, out[(n - 2 - t : ℕ)]? = some y :=
        ⟨out[(n - 2 - t : ℕ)], List.getElem?_eq_getElem (by omega)⟩
      rw [hy] at hval
      refine (stepW (q' := (Ph.CV, q, some y, b, f)) (w := out[(n - 1 - t : ℕ)]?) (mv := .left)
        hval rfl (WT_step out s t (by omega) (by omega)).symm (rfl)).cast ?_
      beta_reduce
      rw [show n - 1 - (t + 1) = n - 2 - t by omega, hy]
      congr 1
      simp only [mvd_left]; push_cast; ring)
  have e4 : RB (simM P) ⟨(Ph.CV, q, out[(n - 1 - (n - 1) : ℕ)]?, b, f), WT out s (n - 1),
        s + n - 2 - ((n - 1 : ℕ) : ℤ)⟩ ⟨(Ph.CK, q, out[0]?, b, f), ST out (s - 1), s - 2⟩ 1 := by
    refine stepW (x := none) ?_ (by rw [show n - 1 - (n - 1) = 0 by omega]; rfl) ?_
      (by simp only [mvd_left]; omega)
    · unfold WT; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · rw [show s + n - 2 - ((n - 1 : ℕ) : ℤ) = s - 1 by omega]
      exact (WT_end out s hs hn).symm
  exact ⟨out[0]?, ((((e1.trans w).trans e2).trans e3).trans loop |>.trans e4).mono (by omega)⟩
theorem shift_all (q : Fin (P.states + 1)) (b : Option Bool) (f : Bool) (out : List Bool)
    (hn : 0 < out.length) (s0 : ℤ) (a : Option Bool) :
    ∀ t : ℕ, t ≤ s0 → ∃ a', RB (simM P) ⟨(Ph.CK, q, a, b, f), ST out s0, s0 - 1⟩
      ⟨(Ph.CK, q, a', b, f), ST out (s0 - t), s0 - t - 1⟩ (t * (2 * out.length + 3)) := by
  intro t
  induction t with
  | zero => intro _; exact ⟨a, by simpa using RB.refl _⟩
  | succ t ih =>
    intro ht
    obtain ⟨a1, h1⟩ := ih (by omega)
    obtain ⟨a2, h2⟩ := shift_pass P q a1 b f out (s0 - t) (by omega) hn
    refine ⟨a2, ((h1.trans h2).cast ?_).mono (le_of_eq (by ring))⟩
    rw [show s0 - (t : ℤ) - 2 = s0 - ((t + 1 : ℕ) : ℤ) - 1 by push_cast; ring,
      show s0 - (t : ℤ) - 1 = s0 - ((t + 1 : ℕ) : ℤ) by push_cast; ring]
theorem halt_none (q : Fin (P.states + 1)) (a b : Option Bool) (f : Bool) (τ : ℤ → Option Bool) (h : ℤ) :
    machineStep (simM P) ⟨(Ph.HALT, q, a, b, f), τ, h⟩ = none := rfl
theorem cleanup (q : Fin (P.states + 1)) (τ : ℤ → Option Bool) (j lo hi : ℤ) (out : List Bool)
    (H : SimInv τ j (Turing.Tape.mk₁ (out.map bitSymbol)) lo hi) (hj1 : lo ≤ j) (hj2 : j ≤ hi) :
    ∃ c, RB (simM P) ⟨(Ph.CLa, q, none, none, false), τ, 3 * j + 1⟩ c
      (20 * ((hi - lo + 2).toNat + out.length + 1) ^ 2) ∧
      machineStep (simM P) c = none ∧ c.tape = tapeOf out := by
  obtain ⟨hn, hτ⟩ := halt_tape τ j lo hi out H hj1 hj2
  have hlo := H.lo_le
  have hhi := H.hi_ge
  subst hτ
  set n := out.length with hnn
  set D := (hi - lo + 2).toNat with hD
  have hD' : (D : ℤ) = hi - lo + 2 := by omega
  have e0 : RB (simM P) ⟨(Ph.CLa, q, none, none, false), CTg hi j out 0 (fl lo hi), 3 * j + 1⟩
      ⟨(Ph.CL, q, none, none, false), CTg hi j out 0 (fl lo hi), 3 * (j - 1) + 2⟩ 2 :=
    (stepP (h' := 3 * j) rfl rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)).trans (stepP rfl rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring))
  obtain ⟨a, K, hK1, hK2, hc⟩ := copy_all P q lo hi j out hlo hhi hj1 hj2 hn n le_rfl
  have hce := copy_end P q a none (decide (0 < n)) lo hi j out hlo hhi hn K hK1 hK2
  have her := erase_all P q a none (decide (0 < n)) lo hi j out hlo hhi
  rw [erased_tape lo hi j out hlo hhi hn] at her
  have hcm := cm_walk P q a none (decide (0 < n)) out lo (3 * hi + 6) hlo (by omega)
  have pre := ((((e0.trans hc).trans hce).trans her).trans hcm)
  have hB : 2 + n * (9 * D + 2 * n + 12) + (6 * D + 8) + (3 * (hi - lo + 1).toNat + 1) +
      (-1 - 3 * lo).toNat ≤ n * (9 * D + 2 * n + 12) + 15 * D + 11 := by omega
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · have hnil : out = [] := List.eq_nil_of_length_eq_zero (by omega)
    have e : RB (simM P) ⟨(Ph.CM, q, a, none, decide (0 < n)), ST out (3 * hi + 6), -1⟩
        ⟨(Ph.HALT, q, a, none, false), Function.update (ST out (3 * hi + 6)) (-1) none, -1⟩ 1 := by
      rw [h0]
      exact stepW (x := some true) (by unfold ST; rw [if_pos rfl]) rfl rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
    refine ⟨_, (pre.trans e).mono ?_, halt_none P _ _ _ _ _ _, ?_⟩
    · rw [h0] at hB ⊢; nlinarith
    · simp only; subst hnil; exact ST_nil_halt _
  · have hf : decide (0 < n) = true := by simp [hpos]
    rw [hf] at pre
    have e : RB (simM P) ⟨(Ph.CM, q, a, none, true), ST out (3 * hi + 6), -1⟩
        ⟨(Ph.CN, q, a, none, true), ST out (3 * hi + 6), 0⟩ 1 :=
      stepP (x := some true) (by unfold ST; rw [if_pos rfl]) rfl (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
    have hcn := cn_walk P q a none true out (3 * hi + 6) (by omega) hpos
    obtain ⟨a', hsh⟩ := shift_all P q none true out hpos (3 * hi + 6) a (3 * hi + 6).toNat (by omega)
    rw [show 3 * hi + 6 - ((3 * hi + 6).toNat : ℤ) = 0 by omega] at hsh
    have e2 : RB (simM P) ⟨(Ph.CK, q, a', none, true), ST out 0, 0 - 1⟩
        ⟨(Ph.HALT, q, a', none, true), Function.update (ST out 0) (-1) none, -1⟩ 1 :=
      stepW (x := some true) (by unfold ST; rw [if_pos (by norm_num)]) rfl (by norm_num) (by simp only [mvd_left, mvd_right, mvd_stay] <;> push_cast <;> ring)
    refine ⟨_, ((((pre.trans e).trans hcn).trans hsh).trans e2).mono ?_, halt_none P _ _ _ _ _ _,
      ST_zero_halt out⟩
    have h3 : (3 * hi + 6).toNat ≤ 3 * D := by omega
    have h4 : (3 * hi + 6).toNat * (2 * n + 3) ≤ 3 * D * (2 * n + 3) := Nat.mul_le_mul_right _ h3
    nlinarith
end AnonymousDirectedCounting.Exact.ADCSim
end
section
set_option autoImplicit false
open AnonymousDirectedCounting.Exact
namespace AnonymousDirectedCounting.Exact.ADCSim
open Counting.Machine
theorem binary_simulation_aux (program : Counting.Machine.Program) (input out : List Bool)
    (steps : ℕ) (cfg : Counting.Machine.Config program)
    (hh : Counting.Machine.HaltsAt program input steps cfg)
    (hd : cfg.tape.denotes = Turing.Tape.mk₁ (out.map Counting.Machine.bitSymbol)) :
    ∃ T, T ≤ 1000 * (input.length + steps + out.length + 1) ^ 2 ∧
      MachineRuns (simM program) input T out := by
  obtain ⟨hrun, hstop⟩ := hh
  set L := input.length with hL
  set n := out.length with hn
  have e1 := expand_flag program input
  have hR0 : SRel program (initial program input)
      ⟨(Ph.SR1, 0, none, none, false), initTape input, 0⟩ (-1) ((L : ℤ) - 1) :=
    ⟨0, none, none, initTape input, by simp [initial], by
      have : (initial program input).tape.denotes = Turing.Tape.mk₁ (input.map bitSymbol) := by
        simp [initial]
      rw [this]; exact simInv_init input⟩
  obtain ⟨pc, lo, hi, e2, hR, b1, b2, b3, b4⟩ := sim_run program steps _ cfg _ _ _ hR0 hrun
  obtain ⟨τ, j, lo', hi', e3, H, hj1, hj2, c1, c2, c3, c4⟩ := sim_halt program cfg pc lo hi hR hstop
  rw [hd] at H
  obtain ⟨c, e4, hc1, hc2⟩ := cleanup program cfg.control τ j lo' hi' out H hj1 hj2
  obtain ⟨t, ht, hreach⟩ := (((e1.trans e2).trans e3).trans e4)
  refine ⟨t, ?_, c, ?_, hc1, hc2⟩
  · set D := (hi' - lo' + 2).toNat with hD
    have hD1 : D ≤ L + 2 * steps + 4 := by omega
    have hD2 : D + n + 1 ≤ 5 * (L + steps + n + 1) := by omega
    have hD3 : (D + n + 1) ^ 2 ≤ (5 * (L + steps + n + 1)) ^ 2 := Nat.pow_le_pow_left hD2 2
    nlinarith
  · exact hreach
end AnonymousDirectedCounting.Exact.ADCSim
theorem binary_simulation (program : Counting.Machine.Program) :
    ∃ (M : BinaryMachine) (C k : ℕ), 0 < C ∧ ∀ (input out : List Bool) (steps : ℕ)
      (cfg : Counting.Machine.Config program),
      Counting.Machine.HaltsAt program input steps cfg →
      cfg.tape.denotes = Turing.Tape.mk₁ (out.map Counting.Machine.bitSymbol) →
      ∃ T, T ≤ C * (input.length + steps + out.length + 1) ^ k ∧ MachineRuns M input T out :=
  ⟨ADCSim.simM program, 1000, 2, by norm_num, fun input out steps cfg hh hd =>
    ADCSim.binary_simulation_aux program input out steps cfg hh hd⟩
end
section
set_option autoImplicit false
namespace P3G
open Counting Counting.StackMachine Counting.Executable AnonymousDirectedCounting.Exact
def PolyB (f : ℕ → ℕ) : Prop := ∃ C k : ℕ, ∀ N, f N ≤ C * (N + 1) ^ k
theorem polyB_const (c : ℕ) : PolyB (fun _ => c) := ⟨c, 0, fun N => by simp⟩
theorem polyB_id : PolyB (fun N => N) := ⟨1, 1, fun N => by simp⟩
theorem polyB_add {f g : ℕ → ℕ} (hf : PolyB f) (hg : PolyB g) : PolyB (fun N => f N + g N) := by
  obtain ⟨C1, k1, h1⟩ := hf
  obtain ⟨C2, k2, h2⟩ := hg
  refine ⟨C1 + C2, k1 + k2, fun N => ?_⟩
  have a : (N + 1) ^ k1 ≤ (N + 1) ^ (k1 + k2) := Nat.pow_le_pow_right (by omega) (by omega)
  have b : (N + 1) ^ k2 ≤ (N + 1) ^ (k1 + k2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc f N + g N ≤ C1 * (N + 1) ^ k1 + C2 * (N + 1) ^ k2 := Nat.add_le_add (h1 N) (h2 N)
    _ ≤ C1 * (N + 1) ^ (k1 + k2) + C2 * (N + 1) ^ (k1 + k2) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ a) (Nat.mul_le_mul_left _ b)
    _ = _ := by ring
theorem polyB_mul {f g : ℕ → ℕ} (hf : PolyB f) (hg : PolyB g) : PolyB (fun N => f N * g N) := by
  obtain ⟨C1, k1, h1⟩ := hf
  obtain ⟨C2, k2, h2⟩ := hg
  refine ⟨C1 * C2, k1 + k2, fun N => ?_⟩
  calc f N * g N ≤ (C1 * (N + 1) ^ k1) * (C2 * (N + 1) ^ k2) := Nat.mul_le_mul (h1 N) (h2 N)
    _ = _ := by ring
theorem polyB_pow {f : ℕ → ℕ} (hf : PolyB f) (k : ℕ) : PolyB (fun N => f N ^ k) := by
  induction k with
  | zero => simpa using polyB_const 1
  | succ k ih => simpa [pow_succ] using polyB_mul ih hf
theorem exec_length {R : Routine 254} {s s' : Fin (254 + 2) → List Bool} {time : ℕ}
    (h : Routine.Executes R s time s') (r : Fin (254 + 2)) :
    (s' r).length ≤ (∑ i, (s i).length) + time := by
  obtain ⟨fin, run, _, rfl⟩ := h
  have hd := run_dataLength (program := R.program) ⟨0, s⟩ fin time run
  have hr : (fin.store r).length ≤ fin.dataLength :=
    Finset.single_le_sum (f := fun i => (fin.store i).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ r)
  exact hr.trans hd
theorem sum_inputStore (w : List Bool) :
    (∑ i, (Routine.inputStore 254 w i).length) = w.length := by
  simp [Routine.inputStore, apply_ite List.length]
theorem sum_outputStore (w : List Bool) :
    (∑ i, (Routine.outputStore 254 w i).length) = w.length := by
  simp [Routine.outputStore, apply_ite List.length]
theorem inputStore_zero (w : List Bool) : Routine.inputStore 254 w 0 = w := if_pos rfl
theorem outputStore_one (w : List Bool) : Routine.outputStore 254 w 1 = w := if_pos rfl
theorem machine_exists (core : Bool) : ∃ (M : BinaryMachine) (C k : ℕ), ∀ (ell : ℕ) (D : Vista)
    (msgs : List (Vista × ℕ)) (d : ℕ), D.valid = true →
    (∀ m ∈ msgs, m.1.valid = true ∧ 0 < m.2 ∧ (m.1.node m.1.bottom).level = (D.node D.bottom).level) →
    ∀ st : LocalState, advT core ⟨ell, D, none⟩ msgs d = some st →
    ∃ T ≤ C * ((ourInput ell D msgs d).length + 1) ^ k,
      MachineRuns M (ourInput ell D msgs d) T (ourOutput st.output st.vista) := by
  obtain ⟨R1, C1, k1, h1⟩ := convIn_exists
  obtain ⟨R2, C2, k2, h2⟩ := advance_exists core
  obtain ⟨R3, C3, k3, h3⟩ := convOut_exists
  let R := Routine.sequence (Routine.sequence R1 R2) R3
  obtain ⟨M, Cs, ks, _, hsim⟩ := binary_simulation (Compiler.compile R.program)
  let f1 : ℕ → ℕ := fun N => C1 * (N + 1) ^ k1
  let fw2 : ℕ → ℕ := fun N => N + f1 N
  let f2 : ℕ → ℕ := fun N => C2 * (fw2 N + 1) ^ k2
  let fw3 : ℕ → ℕ := fun N => fw2 N + f2 N
  let f3 : ℕ → ℕ := fun N => C3 * (fw3 N + 1) ^ k3
  let fs : ℕ → ℕ := fun N => f1 N + 1 + f2 N + 1 + f3 N
  let fo : ℕ → ℕ := fun N => N + fs N
  let ftime : ℕ → ℕ := fun N => 20 * (N + 254 + fs N + 4) ^ 2
  let fT : ℕ → ℕ := fun N => Cs * (N + ftime N + fo N + 1) ^ ks
  have p1 : PolyB f1 := polyB_mul (polyB_const C1) (polyB_pow (polyB_add polyB_id (polyB_const 1)) k1)
  have pw2 : PolyB fw2 := polyB_add polyB_id p1
  have p2 : PolyB f2 := polyB_mul (polyB_const C2) (polyB_pow (polyB_add pw2 (polyB_const 1)) k2)
  have pw3 : PolyB fw3 := polyB_add pw2 p2
  have p3 : PolyB f3 := polyB_mul (polyB_const C3) (polyB_pow (polyB_add pw3 (polyB_const 1)) k3)
  have ps : PolyB fs := polyB_add (polyB_add (polyB_add (polyB_add p1 (polyB_const 1)) p2)
    (polyB_const 1)) p3
  have po : PolyB fo := polyB_add polyB_id ps
  have ptime : PolyB ftime := polyB_mul (polyB_const 20)
    (polyB_pow (polyB_add (polyB_add (polyB_add polyB_id (polyB_const 254)) ps) (polyB_const 4)) 2)
  have pT : PolyB fT := polyB_mul (polyB_const Cs)
    (polyB_pow (polyB_add (polyB_add (polyB_add polyB_id ptime) po) (polyB_const 1)) ks)
  obtain ⟨C, k, hC⟩ := pT
  refine ⟨M, C, k, ?_⟩
  intro ell D msgs d hv hm st hst
  obtain ⟨t1, ht1, e1⟩ := h1 ell D msgs d
  obtain ⟨t2, ht2, e2⟩ := h2 ell D msgs d hv hm st hst
  obtain ⟨t3, ht3, e3⟩ := h3 st.output st.leaders st.vista
  have e := (e1.sequence e2).sequence e3
  set w := ourInput ell D msgs d with hw
  set N := w.length with hN
  have l2 : (theirInput ell D msgs d).length ≤ N + t1 := by
    have := exec_length e1 0
    rwa [sum_inputStore, inputStore_zero] at this
  have l3 : (theirOutput st.output st.leaders st.vista).length ≤
      (theirInput ell D msgs d).length + t2 := by
    have := exec_length e2 1
    rwa [sum_inputStore, outputStore_one] at this
  have lo : (ourOutput st.output st.vista).length ≤ N + (t1 + 1 + t2 + 1 + t3) := by
    have := exec_length e 1
    rwa [sum_inputStore, outputStore_one] at this
  have b1 : t1 ≤ f1 N := ht1
  have bw2 : (theirInput ell D msgs d).length ≤ fw2 N := by
    show _ ≤ N + f1 N; omega
  have b2 : t2 ≤ f2 N :=
    ht2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have bw3 : (theirOutput st.output st.leaders st.vista).length ≤ fw3 N := by
    show _ ≤ fw2 N + f2 N; omega
  have b3 : t3 ≤ f3 N :=
    ht3.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have bs : t1 + 1 + t2 + 1 + t3 ≤ fs N := by
    show _ ≤ f1 N + 1 + f2 N + 1 + f3 N; omega
  have bo : (ourOutput st.output st.vista).length ≤ fo N := by
    show _ ≤ N + fs N; omega
  obtain ⟨fin, run, halt, store⟩ := e
  have hh : StackMachine.HaltsAt R.program w (t1 + 1 + t2 + 1 + t3) fin := ⟨run, halt⟩
  obtain ⟨time, out, htime, hhalt, htape⟩ := Compiler.compile_halts hh
  have hstore : fin.store 1 = ourOutput st.output st.vista := by
    rw [store]; exact outputStore_one _
  rw [hstore] at htape
  obtain ⟨T, hT, hrun⟩ := hsim w (ourOutput st.output st.vista) time out hhalt htape
  refine ⟨T, ?_, hrun⟩
  have btime : time ≤ ftime N := by
    refine htime.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    show N + 254 + (t1 + 1 + t2 + 1 + t3) + 4 ≤ N + 254 + fs N + 4
    omega
  have bT : T ≤ fT N := by
    refine hT.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    show N + time + (ourOutput st.output st.vista).length + 1 ≤ N + ftime N + fo N + 1
    omega
  exact bT.trans (hC N)
end P3G
end
section
set_option autoImplicit false
open P3G
namespace AnonymousDirectedCounting.Exact
namespace P3G
open Counting.Executable
theorem inboxAt_replicate (t : ℕ) (k : ℕ) (h : History t) :
    inboxAt t (Multiset.replicate k (⟨t, h⟩ : VistaState)) = Multiset.replicate k h := by
  induction k with
  | zero => simp [inboxAt]
  | succ k ih =>
    rw [Multiset.replicate_succ, Multiset.replicate_succ]
    unfold inboxAt at ih ⊢
    rw [Multiset.filterMap_cons_some _ _ _ (b := h) (by simp), ih]
theorem inboxAt_sum {m : ℕ} (t : ℕ) (s : Finset (Fin m)) (k : Fin m → ℕ) (h : Fin m → History t) :
    inboxAt t (∑ y ∈ s, Multiset.replicate (k y) (⟨t, h y⟩ : VistaState)) =
      ∑ y ∈ s, Multiset.replicate (k y) (h y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [inboxAt]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, ← inboxAt_replicate t (k a) (h a)]
    unfold inboxAt
    rw [Multiset.filterMap_add]
noncomputable def prot : Bool → Protocol VistaState
  | true => coreProtocol
  | false => sharpProtocol
def stopT : Bool → ℕ → ℕ → ℕ
  | true, n, _ => 2 * n - 1
  | false, n, ell => sharpTime n ell
theorem prot_update (core : Bool) (ell : ℕ) (s : VistaState) (msgs : Multiset VistaState) (d : ℕ) :
    (prot core).update ell s msgs d = vistaUpdate s msgs d := by
  cases core <;> rfl
variable {n : ℕ}
theorem exec_active (core : Bool) (G : NetworkModel n) : ∀ t : ℕ,
    (∀ r < t, ∀ y, (execution (prot core) G r y).2 = none) →
    ∀ x, execution (prot core) G t x =
      (⟨t, history G t x⟩, if t = 0 then none else (prot core).output ⟨t, history G t x⟩ G.leaders.card) := by
  intro t
  induction t with
  | zero => intro _ x; cases core <;> rfl
  | succ t ih =>
    intro hnone x
    have hold : ∀ y, execution (prot core) G t y =
        (⟨t, history G t y⟩, if t = 0 then none else
          (prot core).output ⟨t, history G t y⟩ G.leaders.card) :=
      ih (fun r hr y => hnone r (by omega) y)
    have hnt : ∀ y, (execution (prot core) G t y).2 = none := fun y => hnone t (by omega) y
    have hrec : received G (t + 1) (execution (prot core) G t) x =
        ∑ y : Fin n, Multiset.replicate (G.arcs (t + 1) y x) (⟨t, history G t y⟩ : VistaState) := by
      unfold received
      apply Finset.sum_congr rfl
      intro y _
      rw [hnt y, hold y]
      simp
    show (if (execution (prot core) G t x).2.isSome then execution (prot core) G t x else
      ((prot core).update G.leaders.card (execution (prot core) G t x).1
        (received G (t + 1) (execution (prot core) G t) x) (outdegree G (t + 1) x),
       (prot core).output ((prot core).update G.leaders.card (execution (prot core) G t x).1
        (received G (t + 1) (execution (prot core) G t) x) (outdegree G (t + 1) x))
        G.leaders.card)) = _
    rw [hnt x]
    simp only [Option.isSome_none, Bool.false_eq_true, if_false]
    rw [hrec, hold x]
    have hupd : (prot core).update G.leaders.card (⟨t, history G t x⟩ : VistaState)
        (∑ y : Fin n, Multiset.replicate (G.arcs (t + 1) y x) (⟨t, history G t y⟩ : VistaState))
        (outdegree G (t + 1) x) = ⟨t + 1, history G (t + 1) x⟩ := by
      rw [prot_update]
      unfold vistaUpdate
      simp only
      rw [inboxAt_sum t Finset.univ (fun y => G.arcs (t + 1) y x) (fun y => history G t y)]
      rfl
    rw [hupd]
    simp
theorem exec_frozen {S : Type} (A : Protocol S) (G : NetworkModel n) (y : Fin n) (T : ℕ)
    (h : (execution A G T y).2.isSome = true) : ∀ k, execution A G (T + k) y = execution A G T y
  | 0 => rfl
  | k + 1 => by
    have ih := exec_frozen A G y T h k
    have step : execution A G (T + k + 1) y = execution A G (T + k) y := by
      show (if (execution A G (T + k) y).2.isSome then execution A G (T + k) y else _) = _
      rw [ih, if_pos h]
    rw [← Nat.add_assoc, step, ih]
theorem encodeBits_length (w : List Bool) : (encodeBits w).length = 2 * w.length + 1 := by
  induction w with
  | nil => simp [encodeBits]
  | cons b w ih =>
    simp only [encodeBits, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    simp at ih ⊢
    omega
theorem encodeNat_length (a : ℕ) : (encodeNat a).length = 2 * a.size + 1 := by
  rw [encodeNat, encodeBits_length, Nat.size_eq_bits_len]
theorem size_le_self (a : ℕ) : a.size ≤ a := Nat.size_le.mpr Nat.lt_two_pow_self
theorem vistaBudget_horizon (n depth bits : Nat) (horizon : depth ≤ 2*n) :
    ((depth+1)*n)*(8*(depth+(depth+1)*n+bits+n+1)+9+
      n*(4*(depth+(depth+1)*n+bits+n+1)+2))+2 ≤ 400*(n+bits+1)^5 := by
  let N := n+bits+1
  have positive : 1 ≤ N := by dsimp [N];omega
  have pop : n ≤ N := by dsimp [N];omega
  have time : depth ≤ 2*N := by omega
  have linear2 : N ≤ N^2 := Nat.le_self_pow (by decide) _
  have count : (depth+1)*n ≤ 3*N^2 := by
    have a : depth+1 ≤ 3*N := by omega
    have product := Nat.mul_le_mul a pop
    nlinarith only [product]
  have fields : depth+(depth+1)*n+bits+n+1 ≤ 8*N^2 := by omega
  have factor : 4*(depth+(depth+1)*n+bits+n+1)+2 ≤ 34*N^2 := by omega
  have scale := Nat.mul_le_mul pop factor
  have scale' : n*(4*(depth+(depth+1)*n+bits+n+1)+2) ≤ 34*N^3 := by
    convert scale using 1; ring
  have two3 : N^2 ≤ N^3 := Nat.pow_le_pow_right positive (by decide)
  have one3 : 1 ≤ N^3 := one_le_pow₀ positive
  have inner : 8*(depth+(depth+1)*n+bits+n+1)+9+
      n*(4*(depth+(depth+1)*n+bits+n+1)+2) ≤ 107*N^3 := by omega
  have total := Nat.mul_le_mul count inner
  have total' : ((depth+1)*n)*(8*(depth+(depth+1)*n+bits+n+1)+9+
      n*(4*(depth+(depth+1)*n+bits+n+1)+2)) ≤ 321*N^5 := by
    convert total using 1; ring
  have one5 : 1 ≤ N^5 := one_le_pow₀ positive
  change _ ≤ 400*N^5
  omega
theorem sharpTime_le (a b : ℕ) : sharpTime a b ≤ 2 * a := by
  unfold sharpTime; split_ifs <;> omega
theorem stopT_le (core : Bool) (a b : ℕ) : stopT core a b ≤ 2 * a := by
  cases core
  · exact sharpTime_le a b
  · show 2 * a - 1 ≤ 2 * a; omega
noncomputable def dec : Bool → (ell t : ℕ) → Counting.FullHistory t → Option ℕ
  | true => Counting.TimingProtocol.coreDecision
  | false => Counting.TimingProtocol.optimizedDecision
theorem sched_history (core : Bool) (ell : ℕ) (positive : 0 < ell) (vista : Vista)
    (valid : vista.valid = true) (depth : ℕ) (H : Counting.FullHistory depth)
    (level : (vista.node vista.bottom).level = depth)
    (history : decodeNode vista depth vista.bottom = H) :
    schedOut core ell vista = dec core ell depth H := by
  cases core
  · exact scheduledOutput_history ell positive vista valid depth H level history
  · exact coreScheduledOutput_history ell vista valid depth H level history
theorem dec_before (core : Bool) (G : ℕ → Fin n → Fin n → ℕ) (leader : Fin n → Bool) (ell t : ℕ)
    (obs : Fin n) (valid : Counting.Admissible ell G leader) (h : t < stopT core n ell) :
    dec core ell t (Counting.history G leader t obs) = none := by
  cases core
  · apply Counting.TimingProtocol.optimizedDecision_before G leader ell t obs valid
    rw [Fintype.card_fin, optimizedTime_eq]; exact h
  · apply Counting.TimingProtocol.coreDecision_before G leader ell t obs valid
    rw [Fintype.card_fin]; exact h
theorem dec_at (core : Bool) (G : ℕ → Fin n → Fin n → ℕ) (leader : Fin n → Bool) (ell t : ℕ)
    (obs : Fin n) (valid : Counting.Admissible ell G leader) (h : stopT core n ell = t) :
    dec core ell t (Counting.history G leader t obs) = some n := by
  subst h
  cases core
  · have := Counting.TimingProtocol.optimizedDecision_at G leader ell obs valid
    rw [Fintype.card_fin, optimizedTime_eq] at this
    exact this
  · have := Counting.TimingProtocol.coreDecision_at G leader ell obs valid
    rw [Fintype.card_fin] at this
    exact this
theorem input_length_bound (ell : ℕ) (D : Vista) (msgs : List (Vista × ℕ)) (d K Ms : ℕ)
    (hK : n + Ms + 1 ≤ K) (hell : ell ≤ n) (hD : (Counting.Encoding.vista.encode D).length ≤ 400 * K ^ 5)
    (hd : d.size ≤ Ms) (hlen : msgs.length ≤ n)
    (hm : ∀ m ∈ msgs, (Counting.Encoding.vista.encode m.1).length ≤ 400 * K ^ 5 ∧ m.2.size ≤ Ms) :
    (ourInput ell D msgs d).length + 1 ≤ 2000 * K ^ 6 := by
  have hK1 : 1 ≤ K := by omega
  have k5 : K ^ 5 ≤ K ^ 6 := Nat.pow_le_pow_right hK1 (by omega)
  have k1 : K ≤ K ^ 6 := Nat.le_self_pow (by omega) _
  have k56 : K * K ^ 5 = K ^ 6 := by ring
  let B := 2 * (1 + 400 * K ^ 5) + 1 + (2 * Ms + 1)
  have hsum : ((msgs.map (fun m => (true :: Counting.Encoding.vista.encode m.1, m.2))).flatMap
      (fun p => encodeBits p.1 ++ encodeNat p.2)).length ≤ n * B := by
    rw [List.flatMap_map, List.length_flatMap]
    have hb : ∀ x ∈ msgs.map (fun m : Vista × ℕ => (encodeBits (true :: Counting.Encoding.vista.encode m.1) ++
        encodeNat m.2).length), x ≤ B := by
      intro x hx
      obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hx
      obtain ⟨h1, h2⟩ := hm m hm'
      simp only [List.length_append, encodeBits_length, encodeNat_length, List.length_cons]
      show _ ≤ 2 * (1 + 400 * K ^ 5) + 1 + (2 * Ms + 1)
      omega
    have := List.sum_le_card_nsmul _ B hb
    simp only [List.length_map, smul_eq_mul] at this
    exact this.trans (Nat.mul_le_mul_right _ hlen)
  have hnB : n * B ≤ 800 * K ^ 6 + 6 * K ^ 6 := by
    have a1 : n * (800 * K ^ 5) ≤ 800 * K ^ 6 := by
      calc n * (800 * K ^ 5) ≤ K * (800 * K ^ 5) := Nat.mul_le_mul_right _ (by omega)
        _ = 800 * K ^ 6 := by ring
    have a2 : n * (2 * Ms + 4) ≤ 6 * K ^ 6 := by
      calc n * (2 * Ms + 4) ≤ K * (6 * K) := Nat.mul_le_mul (by omega) (by omega)
        _ = 6 * K ^ 2 := by ring
        _ ≤ 6 * K ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hK1 (by omega))
    have : n * B = n * (800 * K ^ 5) + n * (2 * Ms + 4) := by
      show n * (2 * (1 + 400 * K ^ 5) + 1 + (2 * Ms + 1)) = _
      ring
    omega
  have hlen' : ((msgs.map (fun m => (true :: Counting.Encoding.vista.encode m.1, m.2)))).length.size ≤ K := by
    rw [List.length_map]
    exact (size_le_self _).trans (by omega)
  have hell' : ell.size ≤ K := (size_le_self _).trans (by omega)
  unfold ourInput localInput
  simp only [List.length_append, encodeNat_length, encodeBits_length, List.length_cons]
  omega
theorem eval_le (p : Polynomial ℕ) (x : ℕ) : p.eval x ≤ p.eval 1 * (1 + x) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [one_pow, mul_one]
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) i).trans
    (Nat.pow_le_pow_right (by omega) hi'))
noncomputable def unenc (w : List Bool) : Vista :=
  match Counting.Encoding.vista.decode w.tail with
  | some (D, _) => D
  | none => default
theorem unenc_enc (D : Vista) : unenc (true :: Counting.Encoding.vista.encode D) = D := by
  unfold unenc
  have := Counting.Encoding.vista.roundtrip D []
  rw [List.append_nil] at this
  simp only [List.tail_cons, this]
theorem sound_cast {next D : Vista} {L t d : ℕ} {msgs : List (Vista × ℕ)} (hL : L = t)
    (h : decodeNode next (L + 1) next.bottom = (decodeNode D L D.bottom, d, receivedHistories L msgs)) :
    decodeNode next (t + 1) next.bottom = (decodeNode D t D.bottom, d, receivedHistories t msgs) := by
  subst hL; exact h
theorem list_map_sum {α β : Type} (φ : α → β) :
    ∀ L : List (Multiset α), (L.map (Multiset.map φ)).sum = L.sum.map φ
  | [] => by simp
  | a :: L => by simp [list_map_sum φ L, Multiset.map_add]
theorem round_main (core : Bool) (G : NetworkModel n) (hG : Admissible G)
    (hup : SimultaneousCountingAt (prot core) G (stopT core n G.leaders.card)) (t : ℕ) (x : Fin n)
    (hx : (execution (prot core) G t x).2 = none) (M : ℕ)
    (mass : ∀ r, 0 < r → r ≤ t + 1 → Counting.Executable.arcMass G.arcs r ≤ M)
    (l : List (List Bool × ℕ))
    (hl : IsCompressedInbox ((received G (t + 1) (execution (prot core) G t) x).map enc) l) :
    ∃ (D : Vista) (msgs : List (Vista × ℕ)) (st : LocalState),
      D.valid = true ∧
      (∀ m ∈ msgs, m.1.valid = true ∧ 0 < m.2 ∧ (m.1.node m.1.bottom).level = (D.node D.bottom).level) ∧
      advT core ⟨G.leaders.card, D, none⟩ msgs (outdegree G (t + 1) x) = some st ∧
      localInput G.leaders.card (enc (execution (prot core) G t x).1) (outdegree G (t + 1) x) l =
        ourInput G.leaders.card D msgs (outdegree G (t + 1) x) ∧
      localOutput (enc ((prot core).update G.leaders.card (execution (prot core) G t x).1
          (received G (t + 1) (execution (prot core) G t) x) (outdegree G (t + 1) x)))
        ((prot core).output ((prot core).update G.leaders.card (execution (prot core) G t x).1
          (received G (t + 1) (execution (prot core) G t) x) (outdegree G (t + 1) x)) G.leaders.card) =
        ourOutput st.output st.vista ∧
      (ourInput G.leaders.card D msgs (outdegree G (t + 1) x)).length + 1 ≤
        2000 * (n + M.size + 1) ^ 6 := by
  classical
  set ell := G.leaders.card with hell
  obtain ⟨_, hPx⟩ := hup
  set T := stopT core n ell with hT
  have htT : t < T := by
    by_contra hge
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hge)
    have hs : (execution (prot core) G T x).2 = some n := (hPx x).2
    have := exec_frozen (prot core) G x T (by rw [hs]; rfl) k
    rw [this, hs] at hx
    exact absurd hx (by simp)
  have hnone : ∀ r < T, ∀ y, (execution (prot core) G r y).2 = none := fun r hr y => (hPx y).1 r hr
  have hact := exec_active core G t (fun r hr y => hnone r (by omega) y)
  have hold : ∀ y, (execution (prot core) G t y).1 = ⟨t, history G t y⟩ := fun y => by rw [hact y]
  have hrec : received G (t + 1) (execution (prot core) G t) x =
      ∑ y : Fin n, Multiset.replicate (G.arcs (t + 1) y x) (⟨t, history G t y⟩ : VistaState) := by
    unfold received
    apply Finset.sum_congr rfl
    intro y _
    rw [hnone t htT y, hold y]
    simp
  have hupd : (prot core).update ell (execution (prot core) G t x).1
      (received G (t + 1) (execution (prot core) G t) x) (outdegree G (t + 1) x) =
      ⟨t + 1, history G (t + 1) x⟩ := by
    rw [hrec, hold x, prot_update]
    unfold vistaUpdate
    simp only
    rw [inboxAt_sum t Finset.univ (fun y => G.arcs (t + 1) y x) (fun y => history G t y)]
    rfl
  have hout : (prot core).output ⟨t + 1, history G (t + 1) x⟩ ell =
      if t + 1 < T then none else some n := by
    have he := exec_active core G (t + 1) (fun r hr y => hnone r (by omega) y) x
    split_ifs with h1
    · have := hnone (t + 1) h1 x
      rw [he] at this
      simpa using this
    · have h2 := (hPx x).2
      rw [show T = t + 1 by omega, he] at h2
      simpa using h2
  choose Dc hDc using fun y => canon_exists G t y
  have hency : ∀ y, enc ⟨t, history G t y⟩ = true :: Counting.Encoding.vista.encode (Dc y) :=
    fun y => enc_of_canon (hDc y)
  have hmsgs : (received G (t + 1) (execution (prot core) G t) x).map enc =
      Counting.incoming (G.arcs (t + 1)) (fun y => true :: Counting.Encoding.vista.encode (Dc y)) x := by
    rw [hrec]
    show (Counting.incoming (G.arcs (t + 1)) (fun y => (⟨t, history G t y⟩ : VistaState)) x).map enc = _
    rw [Counting.incoming_map]
    simp only [hency]
  obtain ⟨hnodup, hpos, hsum⟩ := hl
  have hmem : ∀ p ∈ l, ∃ y, 0 < G.arcs (t + 1) y x ∧ p.1 = true :: Counting.Encoding.vista.encode (Dc y) := by
    intro p hp
    have h1 : Multiset.replicate p.2 p.1 ≤ (l.map (fun p => Multiset.replicate p.2 p.1)).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hp)
    have h2 : p.1 ∈ Multiset.replicate p.2 p.1 := Multiset.mem_replicate.mpr ⟨(hpos p hp).ne', rfl⟩
    have h3 := Multiset.mem_of_le h1 h2
    rw [hsum, hmsgs] at h3
    obtain ⟨y, _, hy⟩ := Multiset.mem_sum.mp h3
    obtain ⟨hne, heq⟩ := Multiset.mem_replicate.mp hy
    exact ⟨y, Nat.pos_of_ne_zero hne, heq⟩
  let msgs : List (Vista × ℕ) := l.map (fun p => (unenc p.1, p.2))
  have hlmap : msgs.map (fun m => (true :: Counting.Encoding.vista.encode m.1, m.2)) = l := by
    simp only [msgs, List.map_map]
    conv_rhs => rw [← List.map_id l]
    apply List.map_congr_left
    intro p hp
    obtain ⟨y, _, hy⟩ := hmem p hp
    obtain ⟨w, c⟩ := p
    simp only at hy
    subst hy
    simp only [Function.comp_apply, id_eq, unenc_enc]
  have hmsgsmem : ∀ m ∈ msgs, ∃ y p, p ∈ l ∧ 0 < G.arcs (t + 1) y x ∧ m = (Dc y, p.2) := by
    intro m hm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    obtain ⟨y, hy0, hy⟩ := hmem p hp
    exact ⟨y, p, hp, hy0, by rw [hy, unenc_enc]⟩
  set D := Dc x with hDdef
  have hDv := (hDc x).props
  have hmv : ∀ m ∈ msgs, m.1.valid = true ∧ 0 < m.2 ∧
      (m.1.node m.1.bottom).level = (D.node D.bottom).level := by
    intro m hm
    obtain ⟨y, p, hp, _, rfl⟩ := hmsgsmem m hm
    exact ⟨(hDc y).props.1, hpos p hp, (hDc y).props.2.1.trans hDv.2.1.symm⟩
  let φ : List Bool → Counting.FullHistory t := fun w => decodeNode (unenc w) t (unenc w).bottom
  have hrh : receivedHistories t msgs =
      Counting.incoming (G.arcs (t + 1)) (Counting.history G.arcs (lead G) t) x := by
    unfold receivedHistories
    have e1 : msgs.map (fun m => Multiset.replicate m.2 (decodeNode m.1 t m.1.bottom)) =
        (l.map (fun p => Multiset.replicate p.2 p.1)).map (Multiset.map φ) := by
      simp only [msgs, List.map_map]
      apply List.map_congr_left
      intro p _
      simp [φ, Multiset.map_replicate]
    rw [e1, list_map_sum, hsum, hmsgs, Counting.incoming_map]
    congr 1
    funext y
    simp only [φ, unenc_enc]
    exact (hDc y).props.2.2.trans (history_bridge G t y).symm
  obtain ⟨next, upd, nv, nl⟩ := updateVista_total D msgs (outdegree G (t + 1) x) hDv.1 hmv
  have snd := (updateVista_sound D msgs (outdegree G (t + 1) x) next upd).2
  unfold Vista.denotes at snd
  have snd' := sound_cast hDv.2.1 snd
  have hnl : (next.node next.bottom).level = t + 1 := by rw [nl, hDv.2.1]
  have hnd : decodeNode next (t + 1) next.bottom = Counting.history G.arcs (lead G) (t + 1) x := by
    rw [snd', hDv.2.2, hrh, ← history_bridge G t x]
    rfl
  have hcanon : IsCanon (t + 1) (history G (t + 1) x) next :=
    update_isCanon D msgs _ next hDv.1 hmv upd hnl (hnd.trans (history_bridge G (t + 1) x))
  have hellpos : 0 < ell := Finset.card_pos.mpr hG.2.1
  have hadv := advT_active core ⟨ell, D, none⟩ msgs (outdegree G (t + 1) x) next rfl hellpos upd
  have hadm := admissible_bridge G hG
  have hsch := sched_history core ell hellpos next nv (t + 1)
    (Counting.history G.arcs (lead G) (t + 1) x) hnl hnd
  have hdec : schedOut core ell next = (prot core).output ⟨t + 1, history G (t + 1) x⟩ ell := by
    rw [hout, hsch]
    split_ifs with h1
    · exact dec_before core G.arcs (lead G) ell (t + 1) x hadm h1
    · exact dec_at core G.arcs (lead G) ell (t + 1) x hadm (by omega)
  refine ⟨D, msgs, _, hDv.1, hmv, hadv, ?_, ?_, ?_⟩
  · rw [hold x, hency x, ← hlmap]
    rfl
  · rw [hupd, enc_of_canon hcanon]
    simp only [ourOutput]
    rw [hdec]
  · 
    have ht2 : t ≤ 2 * n := by have := stopT_le core n ell; omega
    have hvb : ∀ y, (Counting.Encoding.vista.encode (Dc y)).length ≤ 400 * (n + M.size + 1) ^ 5 := by
      intro y
      have h := Counting.Encoding.physical_vista_encoding_length G.arcs (lead G) t y (Dc y)
        (hDc y).props.1 (hDc y).props.2.1 ((hDc y).props.2.2.trans (history_bridge G t y).symm) M
        (fun r hr hr' => mass r hr (by omega))
      simp only [Fintype.card_fin] at h
      exact h.trans (vistaBudget_horizon n t M.size ht2)
    have hcard : Multiset.card ((received G (t + 1) (execution (prot core) G t) x).map enc) ≤ M := by
      rw [Multiset.card_map, hrec, Multiset.card_sum]
      simp only [Multiset.card_replicate]
      refine le_trans ?_ (mass (t + 1) (by omega) le_rfl)
      unfold Counting.Executable.arcMass
      apply Finset.sum_le_sum
      intro y _
      exact Finset.single_le_sum (f := fun z => G.arcs (t + 1) y z) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ x)
    have hmult : ∀ p ∈ l, p.2 ≤ M := by
      intro p hp
      have h1 : Multiset.replicate p.2 p.1 ≤ (l.map (fun p => Multiset.replicate p.2 p.1)).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hp)
      rw [hsum] at h1
      have := Multiset.card_le_card h1
      rw [Multiset.card_replicate] at this
      exact this.trans hcard
    have hlen : msgs.length ≤ n := by
      have hsub : (l.map Prod.fst).toFinset ⊆
          Finset.univ.image (fun y => true :: Counting.Encoding.vista.encode (Dc y)) := by
        intro w hw
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
        obtain ⟨y, _, hy⟩ := hmem p hp
        exact Finset.mem_image.mpr ⟨y, Finset.mem_univ _, hy.symm⟩
      have := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hnodup, List.length_map] at this
      simp only [msgs, List.length_map]
      exact this.trans (Finset.card_image_le.trans (by simp))
    have hd : (outdegree G (t + 1) x).size ≤ M.size := by
      apply Nat.size_le_size
      exact (Counting.Executable.outgoing_le_arcMass G.arcs (t + 1) x).trans
        (mass (t + 1) (by omega) le_rfl)
    apply input_length_bound ell D msgs _ _ M.size le_rfl
      ((Finset.card_le_univ _).trans (by simp)) (hvb x) hd hlen
    intro m hm
    obtain ⟨y, p, hp, _, rfl⟩ := hmsgsmem m hm
    exact ⟨hvb y, Nat.size_le_size (hmult p hp)⟩
theorem final_arith (C k K A B : ℕ) (hK : K ≤ A * B) :
    C * (2000 * K ^ 6) ^ k ≤ (C * (2000 * A ^ 6) ^ k + 1) * B ^ (6 * k) := by
  calc C * (2000 * K ^ 6) ^ k ≤ C * (2000 * (A * B) ^ 6) ^ k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK _)) _)
    _ = C * (2000 * A ^ 6) ^ k * B ^ (6 * k) := by rw [pow_mul]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
theorem poly_impl (core : Bool)
    (hup : ∀ (n : ℕ) (G : NetworkModel n), Admissible G →
      SimultaneousCountingAt (prot core) G (stopT core n G.leaders.card)) :
    HasPolynomialBinaryImplementation (prot core) := by
  obtain ⟨M, C, k, hM⟩ := machine_exists core
  have key : ∀ (n : ℕ) (G : NetworkModel n), Admissible G → ∀ (t : ℕ) (x : Fin n),
      (execution (prot core) G t x).2 = none → ∀ Mb : ℕ,
      (∀ r, 0 < r → r ≤ t + 1 → Counting.Executable.arcMass G.arcs r ≤ Mb) →
      MachineRealizesRound M enc (prot core) G t x (C * (2000 * (n + Mb.size + 1) ^ 6) ^ k) := by
    intro n G hG t x hx Mb mass l hl
    obtain ⟨D, msgs, st, hv, hmv, hadv, hin, hout, hlen⟩ := round_main core G hG (hup n G hG) t x hx Mb mass l hl
    obtain ⟨T, hT, hrun⟩ := hM G.leaders.card D msgs _ hv hmv st hadv
    refine ⟨T, hT.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen _)), ?_⟩
    rw [hin, hout]
    exact hrun
  refine ⟨M, enc, enc_injective, ?_, ?_⟩
  · intro n G hG t x hx
    exact ⟨_, key n G hG t x hx (∑ r ∈ Finset.range (t + 2), Counting.Executable.arcMass G.arcs r)
      (fun r _ hr => Finset.single_le_sum (f := fun r => Counting.Executable.arcMass G.arcs r)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega)))⟩
  · intro p
    let S := p.eval 1
    let e := p.natDegree + 1
    refine ⟨C * (2000 * (S + 3) ^ 6) ^ k + 1, e * (6 * k), by omega, ?_⟩
    intro n G hG harcs t x hx
    have hround := key n G hG t x hx (2 ^ p.eval n) (fun r hr _ => harcs r hr)
    have hK : n + (2 ^ p.eval n).size + 1 ≤ (S + 3) * (1 + n) ^ e := by
      rw [Nat.size_pow]
      have h1 := eval_le p n
      have h2 : (1 + n) ^ p.natDegree ≤ (1 + n) ^ e := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : 1 + n ≤ (1 + n) ^ e := Nat.le_self_pow (by omega) _
      have h4 : S * (1 + n) ^ p.natDegree ≤ S * (1 + n) ^ e := Nat.mul_le_mul_left _ h2
      have h5 : (S + 3) * (1 + n) ^ e = S * (1 + n) ^ e + 3 * (1 + n) ^ e := by ring
      change p.eval n ≤ S * (1 + n) ^ p.natDegree at h1
      omega
    have hbound := final_arith C k _ (S + 3) ((1 + n) ^ e) hK
    rw [← pow_mul] at hbound
    intro l hl
    obtain ⟨T, hT, hrun⟩ := hround l hl
    exact ⟨T, hT.trans hbound, hrun⟩
theorem sharp_poly : HasPolynomialBinaryImplementation sharpProtocol :=
  poly_impl false (fun n G hG => sharp_upper_bound n G hG)
end P3G
end AnonymousDirectedCounting.Exact
open AnonymousDirectedCounting.Exact in
theorem sharp_poly_main : HasPolynomialBinaryImplementation sharpProtocol := P3G.sharp_poly
end
section
set_option autoImplicit false
open AnonymousDirectedCounting.Exact in
theorem core_poly_main : HasPolynomialBinaryImplementation coreProtocol :=
  P3G.poly_impl true (fun n G hG => core_upper_bound n G hG)
end

open AnonymousDirectedCounting.Exact in
theorem solution : HasPolynomialBinaryImplementation coreProtocol := core_poly_main
