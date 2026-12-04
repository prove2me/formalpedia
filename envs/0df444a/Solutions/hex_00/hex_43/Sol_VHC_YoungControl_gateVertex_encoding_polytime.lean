-- Prove2me | solution 1 for VHC.YoungControl.gateVertex_encoding_polytime
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-03T20:42:06.232644+00:00
-- url     : https://prove2.me/submissions/8a24bff9-0d0b-48cd-ab97-3ebc95dda7c8

import Definitions.hex_1e.hex_6f.Def_VHC_IndependentMemberAdd
import Definitions.hex_cc.hex_95.Def_CookPvsNP_StackProgram
import Theorems.hex_10.hex_71.Thm_CookPvsNP_stack_program_polytime
import Theorems.hex_87.hex_40.Thm_CookPvsNP_polynomial_absorb

namespace VHC.YoungControl.GateStack
open CookPvsNP
variable {K : Type} [DecidableEq K]
def store (i o : K) (base : K → List Sym) (s t : List Sym) (k : K) :=
  if k = i then s else if k = o then t else base k

def tallyAct (i o : K) (h : K → Option Sym) (k : K) : StackAct Sym :=
  if k = i then .pop else if k = o ∧ h i = some .one then .push .one else .keep

def tallyLoop (i o : K) : StackProg K Sym :=
  .loop (fun h => (h i).isSome && decide (h i ≠ some .nil)) (.act (tallyAct i o))

def tallyList (i o : K) : StackProg K Sym :=
  .seq (tallyLoop i o) (.act (fun _ k => if k = i then .pop else .keep))

private theorem tallyBody (i o : K) (hne : i ≠ o) (base : K → List Sym)
    (a : Sym) (s t : List Sym) :
    StackProg.applyAct (tallyAct i o) (store i o base (a::s) t) =
      store i o base s (if a = .one then .one::t else t) := by
  funext k
  by_cases hi : k = i
  · subst k; simp [StackProg.applyAct,tallyAct,store,StackAct.apply]
  · by_cases ho : k = o <;> cases a <;>
      simp [StackProg.applyAct,tallyAct,store,StackAct.apply,hi,ho,Ne.symm hne]

private theorem tallySegment (i o : K) (hne : i ≠ o) (base : K → List Sym)
    (w : List Sym) (hw : Sym.nil ∉ w) (end_ t : List Sym) (he : end_.head? = none ∨ end_.head? = some .nil) :
    StackProg.Exec (tallyLoop i o) (store i o base (w ++ end_) t)
      (store i o base end_ (List.replicate (w.count .one) .one ++ t)) (3*w.length+1) := by
  induction w generalizing t with
  | nil => simpa [store,tallyLoop] using
      (StackProg.Exec.loopFalse (test := fun h : K → Option Sym => (h i).isSome && decide (h i ≠ some .nil))
        (p := .act (tallyAct i o)) (s := store i o base end_ t) (by rcases he with h | h <;> simp [store,h]))
  | cons a w ih =>
    have ha : a ≠ .nil := by intro h; subst a; simp at hw
    have hw' : Sym.nil ∉ w := fun h => hw (List.mem_cons_of_mem _ h)
    have h1 := StackProg.Exec.act (tallyAct i o) (store i o base (a :: (w ++ end_)) t)
    rw [tallyBody i o hne] at h1
    have h2 := ih hw' (if a = .one then .one::t else t)
    have run := StackProg.Exec.loopTrue (test := fun h : K → Option Sym => (h i).isSome && decide (h i ≠ some .nil))
      (by simp [store,ha]) h1 h2
    cases a <;> simp_all [tallyLoop,List.count_cons,List.replicate_succ',
      List.append_assoc,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem tallyPrefix (i o : K) (hne : i ≠ o) (base : K → List Sym)
    (w : List Sym) (hw : Sym.nil ∉ w) (s t : List Sym) :
    StackProg.Exec (tallyLoop i o) (store i o base (w ++ .nil :: s) t)
      (store i o base (.nil :: s) (List.replicate (w.count .one) .one ++ t)) (3*w.length+1) := tallySegment i o hne base w hw (.nil::s) t (Or.inr rfl)

def payload (xs : List ℕ) : List Sym :=
  xs.flatMap fun x => Sym.cons :: (List.replicate x .one ++ [.stop])

private theorem payload_no_nil (xs : List ℕ) : Sym.nil ∉ payload xs := by
  simp [payload]

theorem payload_count (xs : List ℕ) : (payload xs).count .one = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [payload,List.count_cons] using congrArg (x + ·) ih

/-- Consume one encoded vertex list, push one unary digit per unit of its sum,
and preserve the input suffix and all other stacks. -/
theorem tallyList_exec (i o : K) (hne : i ≠ o) (base : K → List Sym)
    (xs : List ℕ) (s t : List Sym) :
    StackProg.Exec (tallyList i o) (store i o base (Code.code xs ++ s) t)
      (store i o base s (List.replicate xs.sum .one ++ t)) (3*(payload xs).length+3) := by
  have h := tallyPrefix i o hne base (payload xs) (payload_no_nil xs) s t
  rw [payload_count] at h
  let tmp := List.replicate xs.sum Sym.one ++ t
  have e : StackProg.applyAct (fun (_ : K → Option Sym) k => if k = i then .pop else .keep)
      (store i o base (.nil :: s) tmp) = store i o base s tmp := by
    funext k
    by_cases hk : k = i <;> simp [StackProg.applyAct,hk,store,StackAct.apply]
  have h2 := StackProg.Exec.act (fun (_ : K → Option Sym) k => if k = i then StackAct.pop else .keep)
    (store i o base (.nil :: s) tmp)
  rw [e] at h2
  have result := StackProg.Exec.seq h h2
  change StackProg.Exec _ ((store i o base ((payload xs ++ [.nil]) ++ s) t)) _ _
  simpa [List.append_assoc,tmp,tallyList,Nat.add_assoc] using result

def freshProg (i o : K) : StackProg K Sym :=
  .seq (tallyList i o) (.seq (tallyList i o)
    (.act (fun _ k => if k = o then .push .one else .keep)))

/-- The reduction's fresh vertex is the unary sum over both lists plus one. -/
theorem fresh_exec (i o : K) (hne : i ≠ o) (base : K → List Sym)
    (V U : List ℕ) (s t : List Sym) :
    StackProg.Exec (freshProg i o)
      (store i o base (Code.code V ++ (Code.code U ++ s)) t)
      (store i o base s (List.replicate (gateVertex V U) .one ++ t))
      ((3*(payload V).length+3)+1+((3*(payload U).length+3)+1+1)) := by
  let tmp := List.replicate U.sum Sym.one ++ (List.replicate V.sum Sym.one ++ t)
  have h := StackProg.Exec.act (fun (_ : K → Option Sym) k => if k = o then StackAct.push .one else .keep)
    (store i o base s tmp)
  have e : StackProg.applyAct (fun (_ : K → Option Sym) k => if k = o then .push .one else .keep)
      (store i o base s tmp) = store i o base s (.one :: tmp) := by
    funext k
    by_cases ho : k = o
    · subst k; simp [StackProg.applyAct,store,StackAct.apply,Ne.symm hne]
    · by_cases hi : k = i <;> simp [StackProg.applyAct,store,StackAct.apply,hi,ho,hne]
  rw [e] at h
  have r := StackProg.Exec.seq (tallyList_exec i o hne base V (Code.code U ++ s) t)
    (StackProg.Exec.seq (tallyList_exec i o hne base U s (List.replicate V.sum .one ++ t)) h)
  have hv : List.replicate (gateVertex V U) Sym.one ++ t = .one :: tmp := by
    unfold gateVertex
    rw [List.sum_append, List.replicate_succ, Nat.add_comm V.sum U.sum,
      List.replicate_add, List.cons_append, List.append_assoc]
  rw [hv]
  exact r

def fieldPrefix (w : List Sym) := w.takeWhile (· != Sym.nil)
def remaining (w : List Sym) := w.dropWhile (· != Sym.nil)
def afterField (w : List Sym) := (remaining w).tail
def weight (w : List Sym) := (fieldPrefix w).count .one

private theorem splitWord (w : List Sym) : fieldPrefix w ++ remaining w = w :=
  List.takeWhile_append_dropWhile ..

private theorem prefix_no_nil (w : List Sym) : Sym.nil ∉ fieldPrefix w := by
  induction w with
  | nil => simp [fieldPrefix]
  | cons a w ih => cases a <;> simp_all [fieldPrefix]

private theorem delimiter (w : List Sym) :
    (remaining w).head? = none ∨ (remaining w).head? = some Sym.nil := by
  induction w with
  | nil => simp [remaining]
  | cons a w ih => cases a <;> simp_all [remaining]

theorem tallyAny (i o : K) (hne : i ≠ o) (base : K → List Sym) (w t : List Sym) :
    StackProg.Exec (tallyList i o) (store i o base w t)
      (store i o base (afterField w) (List.replicate (weight w) .one ++ t))
      (3*(fieldPrefix w).length+3) := by
  have h := tallySegment i o hne base (fieldPrefix w) (prefix_no_nil w) (remaining w) t (delimiter w)
  rw [splitWord] at h
  let tmp := List.replicate (weight w) Sym.one ++ t
  have h2 := StackProg.Exec.act (fun (_ : K → Option Sym) k => if k = i then StackAct.pop else .keep)
    (store i o base (remaining w) tmp)
  have e : StackProg.applyAct (fun (_ : K → Option Sym) k => if k = i then .pop else .keep)
      (store i o base (remaining w) tmp) = store i o base (afterField w) tmp := by
    funext k
    by_cases hk : k = i <;> simp [StackProg.applyAct,hk,store,StackAct.apply,afterField]
  rw [e] at h2
  exact StackProg.Exec.seq h h2

theorem field_sizes (w : List Sym) :
    (fieldPrefix w).length + (fieldPrefix (afterField w)).length ≤ w.length := by
  have e := congrArg List.length (splitWord w)
  have f := congrArg List.length (splitWord (afterField w))
  simp only [List.length_append] at e f
  have h : (afterField w).length ≤ (remaining w).length := by simp [afterField]
  omega

end VHC.YoungControl.GateStack

namespace VHC.YoungControl.GateStack
open CookPvsNP

private def pushOut (a : Sym) : StackProg Bool Sym :=
  .act (fun _ k => if k = true then .push a else .keep)

private theorem push_exec (a : Sym) (s t : List Sym) :
    (pushOut a).Exec (store false true (fun _ => []) s t)
      (store false true (fun _ => []) s (a::t)) 1 := by
  have h := StackProg.Exec.act (fun (_ : Bool → Option Sym) k => if k = true then StackAct.push a else .keep)
    (store false true (fun _ => []) s t)
  unfold pushOut
  convert h using 1
  funext k; cases k <;> rfl

private def extractProg : StackProg Bool Sym :=
  .seq (pushOut .stop) (.seq (pushOut .one) (.seq (tallyList false true) (tallyList false true)))

def extracted (w : List Sym) : List Sym :=
  List.replicate (weight (afterField w)) .one ++
    (List.replicate (weight w) .one ++ [.one,.stop])

theorem extracted_polytime : PolyTimeComputable extracted := by
  obtain ⟨k,hk⟩ := polynomial_absorb 3 1 12
  apply stack_program_polytime extractProg false true _ k
  intro w
  have h := StackProg.Exec.seq (push_exec .stop w [])
    (StackProg.Exec.seq (push_exec .one w [.stop])
      (StackProg.Exec.seq (tallyAny false true (by decide) (fun _ => []) w [.one,.stop])
        (tallyAny false true (by decide) (fun _ => []) (afterField w)
          (List.replicate (weight w) .one ++ [.one,.stop]))))
  have hi : (fun j : Bool => if j = false then w else []) =
      store false true (fun _ => []) w [] := by funext j; cases j <;> rfl
  rw [hi]
  refine ⟨_,_,le_trans ?_ (hk w.length),h,rfl⟩
  have := field_sizes w
  simp only [pow_one]; omega

private theorem field_valid (xs : List ℕ) (t : List Sym) :
    weight (Code.code xs ++ t) = xs.sum ∧ afterField (Code.code xs ++ t) = t := by
  have hn : Sym.nil ∉ payload xs := by simp [payload]
  have hp (v : List Sym) (hv : Sym.nil ∉ v) :
      fieldPrefix (v ++ .nil :: t) = v ∧ remaining (v ++ .nil :: t) = .nil :: t := by
    induction v with
    | nil => simp [fieldPrefix,remaining]
    | cons a v ih =>
      have ⟨h₁,h₂⟩ := ih (fun h => hv (List.mem_cons_of_mem _ h))
      cases a <;> simp_all [fieldPrefix,remaining]
  obtain ⟨e₁,e₂⟩ := hp _ hn
  have ec : Code.code xs ++ t = payload xs ++ .nil :: t := by
    change (payload xs ++ [.nil]) ++ t = _
    simp
  simp only [weight,afterField,ec,e₁,e₂,List.tail_cons,and_true]
  exact payload_count xs

theorem extracted_on_code (V U : List ℕ) (tailWord : List Sym) :
    extracted (Code.code V ++ (Code.code U ++ tailWord)) = Code.code (gateVertex V U) := by
  obtain ⟨hv,ht⟩ := field_valid V (Code.code U ++ tailWord)
  have hu := (field_valid U tailWord).1
  unfold extracted
  rw [ht,hu,hv]
  change _ = List.replicate ((V ++ U).sum+1) Sym.one ++ [.stop]
  rw [List.sum_append,Nat.add_comm V.sum U.sum,List.replicate_add,
    List.replicate_add]
  simp only [List.replicate_one,List.append_assoc,List.cons_append,List.nil_append]

end VHC.YoungControl.GateStack
open VHC.YoungControl.GateStack
theorem solution : ∃ f : List VHC.Sym → List VHC.Sym, CookPvsNP.PolyTimeComputable f ∧ ∀ (v u : List ℕ) (s : List VHC.Sym), f (VHC.Code.code v ++ (VHC.Code.code u ++ s)) = VHC.Code.code (VHC.YoungControl.gateVertex v u) := ⟨extracted, extracted_polytime, extracted_on_code⟩
