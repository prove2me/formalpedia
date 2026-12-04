-- Prove2me | solution 1 for VHC.CutField.graph_field_projections
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-03T20:53:22.564153+00:00
-- url     : https://prove2.me/submissions/99957da9-622b-4b70-b894-f83921f3582d

import Definitions.hex_dc.hex_7d.Def_VHC_Elections
import Theorems.hex_e4.hex_0f.Thm_CookPvsNP_stack_transfer
import Theorems.hex_10.hex_71.Thm_CookPvsNP_stack_program_polytime
import Theorems.hex_87.hex_40.Thm_CookPvsNP_polynomial_absorb

namespace VHC.CutField
open CookPvsNP
variable {K : Type} [DecidableEq K]

def regs (i scratch o : K) (base : K → List Sym) (s t r : List Sym) (k : K) :=
  if k = i then s else if k = scratch then t else if k = o then r else base k

def move (i scratch : K) (h : K → Option Sym) (k : K) : StackAct Sym :=
  if k = i then .pop else if k = scratch then
    match h i with | some x => .push x | none => .keep
  else .keep

def before (i : K) (d : Sym) (h : K → Option Sym) := (h i).isSome && decide (h i ≠ some d)

def cut (i scratch o : K) (d : Sym) : StackProg K Sym :=
  .seq (.loop (before i d) (.act (move i scratch)))
    (.seq (.act (move i scratch)) (transferProg scratch (fun k => decide (k = o))))

private theorem move_exec (i j o : K) (hij : i ≠ j) (base : K → List Sym) (a : Sym) (s t r : List Sym) :
    (StackProg.act (move i j)).Exec (regs i j o base (a::s) t r) (regs i j o base s (a::t) r) 1 := by
  have h := StackProg.Exec.act (move i j) (regs i j o base (a::s) t r)
  convert h using 1
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all [StackProg.applyAct,regs,move,StackAct.apply]

private theorem loop_exec (i j o : K) (hij : i ≠ j) (base : K → List Sym) (d : Sym)
    (w : List Sym) (hd : d ∉ w) (s t r : List Sym) :
    (StackProg.loop (before i d) (.act (move i j))).Exec
      (regs i j o base (w ++ d :: s) t r) (regs i j o base (d::s) (w.reverse ++ t) r)
      (3*w.length+1) := by
  induction w generalizing t with
  | nil => simpa using (StackProg.Exec.loopFalse (test := before i d) (p := .act (move i j))
      (s := regs i j o base (d::s) t r) (by simp [before,regs]))
  | cons a w ih =>
    have ha : a ≠ d := by intro e; subst a; simp at hd
    have hw := ih (fun hm => hd (List.mem_cons_of_mem _ hm)) (a::t)
    have h := StackProg.Exec.loopTrue (test := before i d)
      (by simp [before,regs,ha]) (move_exec i j o hij base a (w ++ d::s) t r) hw
    simpa [List.append_assoc,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

/-- Detach the first delimiter-terminated field, including its delimiter, and
prefix it in forward order to the output stack. The scratch stack is cleared. -/
theorem cut_exec (i j o : K) (hij : i ≠ j) (hio : i ≠ o) (hjo : j ≠ o)
    (base : K → List Sym) (d : Sym) (w : List Sym) (hd : d ∉ w) (s r : List Sym) :
    (cut i j o d).Exec (regs i j o base (w ++ d::s) [] r)
      (regs i j o base s [] (w ++ d::r)) (6*w.length+8) := by
  have h := loop_exec i j o hij base d w hd s [] r
  simp only [List.append_nil] at h
  have p := move_exec i j o hij base d s w.reverse r
  let src := regs i j o base s (d::w.reverse) r
  have tr := stack_transfer j (fun k => decide (k=o)) src
  have res : transferStore j (fun k => decide (k=o)) src = regs i j o base s [] (w ++ d::r) := by
    funext k
    by_cases hi : k = i <;> by_cases hj : k = j <;> by_cases ho : k = o <;>
      simp_all [transferStore,regs,src,Ne.symm hij,List.append_assoc]
  rw [res] at tr
  have len : (src j).length = w.length+1 := by simp [src,regs,Ne.symm hij]
  rw [len] at tr
  have run := StackProg.Exec.seq h (StackProg.Exec.seq p tr)
  rw [show 6*w.length+8 = 3*w.length+1+1+(1+1+(3*(w.length+1)+1)) by omega]
  exact run

/-- Framed specification for composing extractions in an arbitrary store. -/
theorem cut_at (i j o : K) (hij : i ≠ j) (hio : i ≠ o) (hjo : j ≠ o)
    (st : K → List Sym) (d : Sym) (w : List Sym) (hd : d ∉ w) (s : List Sym)
    (hi : st i = w ++ d :: s) (hj : st j = []) :
    (cut i j o d).Exec st
      (Function.update (Function.update st i s) o (w ++ d :: st o)) (6*w.length+8) := by
  have h := cut_exec i j o hij hio hjo st d w hd s (st o)
  have e : regs i j o st (w ++ d :: s) [] (st o) = st := by
    funext k
    by_cases a : k = i <;> by_cases b : k = j <;> by_cases c : k = o <;> simp_all [regs]
  rw [e] at h
  convert h using 1
  funext k
  by_cases a : k = i <;> by_cases b : k = j <;> by_cases c : k = o <;>
    simp_all [regs,Function.update]

private theorem loop_missing (i j o : K) (hij : i ≠ j) (base : K → List Sym) (d : Sym)
    (w : List Sym) (hd : d ∉ w) (t r : List Sym) :
    (StackProg.loop (before i d) (.act (move i j))).Exec
      (regs i j o base w t r) (regs i j o base [] (w.reverse ++ t) r)
      (3*w.length+1) := by
  induction w generalizing t with
  | nil => simpa using (StackProg.Exec.loopFalse (test := before i d) (p := .act (move i j))
      (s := regs i j o base [] t r) (by simp [before,regs]))
  | cons a w ih =>
    have ha : a ≠ d := by intro e; subst a; simp at hd
    have hw := ih (fun hm => hd (List.mem_cons_of_mem _ hm)) (a::t)
    have h := StackProg.Exec.loopTrue (test := before i d)
      (by simp [before,regs,ha]) (move_exec i j o hij base a w t r) hw
    simpa [List.append_assoc,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h


/-- Without a delimiter the field extractor drains the whole input, with the
same linear bound. This covers malformed words in the Cook clock. -/
theorem missing_at (i j o : K) (hij : i ≠ j) (hio : i ≠ o) (hjo : j ≠ o)
    (st : K → List Sym) (d : Sym) (hd : d ∉ st i) (hj : st j = []) :
    (cut i j o d).Exec st (Function.update (Function.update st i []) o (st i ++ st o))
      (6*(st i).length+5) := by
  let w := st i
  let r := st o
  have scan := loop_missing i j o hij st d w hd [] r
  simp only [List.append_nil] at scan
  let mid := regs i j o st [] w.reverse r
  have nop : (StackProg.act (move i j)).Exec mid mid 1 := by
    convert StackProg.Exec.act (move i j) mid using 1
    funext k
    by_cases hi : k = i <;> by_cases h : k = j <;>
      simp_all [mid,regs,StackProg.applyAct,move,StackAct.apply]
  have tr := stack_transfer j (fun k => decide (k=o)) mid
  have len : (mid j).length = w.length := by simp [mid,regs,Ne.symm hij]
  rw [len] at tr
  have run := StackProg.Exec.seq scan (StackProg.Exec.seq nop tr)
  have init : regs i j o st w [] r = st := by
    funext k
    by_cases a : k = i <;> by_cases b : k = j <;> by_cases c : k = o <;> simp_all [regs,w,r]
  have fin : transferStore j (fun k => decide (k=o)) mid =
      Function.update (Function.update st i []) o (w ++ st o) := by
    funext k
    by_cases a : k = i <;> by_cases b : k = j <;> by_cases c : k = o <;>
      simp_all [transferStore,mid,regs,w,r,Function.update,Ne.symm hij]
  rw [init,fin] at run
  change (cut i j o d).Exec _ _ (6*w.length+5)
  rw [show 6*w.length+5 = 3*w.length+1+1+(1+1+(3*w.length+1)) by omega]
  exact run

end VHC.CutField

namespace VHC.CutField
open CookPvsNP
variable {K : Type} [DecidableEq K]

structure Field (K : Type) where
  target : K
  term : Sym
  data : List Sym

def Field.word (f : Field K) := f.data ++ [f.term]

def separate (i j : K) : List (K × Sym) → StackProg K Sym
  | [] => .act (fun _ _ => .keep)
  | (o,d)::fs => .seq (cut i j o d) (separate i j fs)

def syntaxOf (fs : List (Field K)) := fs.map fun f => (f.target,f.term)
def words (fs : List (Field K)) := fs.flatMap Field.word
def steps (fs : List (Field K)) := (fs.map fun f => 6*f.data.length+9).sum+1

def place (i : K) (tailWord : List Sym) (st : K → List Sym) :
    List (Field K) → (K → List Sym)
  | [] => st
  | f :: fs => place i tailWord
      (Function.update (Function.update st i (words fs ++ tailWord)) f.target (f.word ++ st f.target)) fs

theorem separate_exec (i j : K) (hne : i ≠ j) (fs : List (Field K))
    (legal : ∀ f ∈ fs, i ≠ f.target ∧ j ≠ f.target ∧ f.term ∉ f.data)
    (s : List Sym) (st : K → List Sym) (hi : st i = words fs ++ s) (hj : st j = []) :
    (separate i j (syntaxOf fs)).Exec st (place i s st fs) (steps fs) := by
  induction fs generalizing st with
  | nil =>
    exact StackProg.Exec.act (fun _ _ => StackAct.keep) st
  | cons f fs ih =>
    obtain ⟨hio,hjo,hd⟩ := legal f (by simp)
    have hin : st i = f.data ++ f.term :: (words fs ++ s) := by
      simpa [words,Field.word,List.append_assoc] using hi
    have run := cut_at i j f.target hne hio hjo st f.term f.data hd _ hin hj
    let next := Function.update (Function.update st i (words fs ++ s)) f.target (f.word ++ st f.target)
    have htail := ih (fun f hf => legal f (List.mem_cons_of_mem _ hf)) next
      (by simp [next,hio]) (by simp [next,hjo,Ne.symm hne,hj])
    have eqword : f.data ++ f.term :: st f.target = f.word ++ st f.target := by simp [Field.word,List.append_assoc]
    rw [eqword] at run
    have total := StackProg.Exec.seq run htail
    change StackProg.Exec _ _ (place i s next fs) _
    have hc : steps (f::fs) = 6*f.data.length+8+1+steps fs := by simp [steps]; omega
    rw [hc]
    exact total

/-- Each of the five graph fields uses its own terminating character. -/
private def vertices (v : List ℕ) : List Sym := v.flatMap fun n => .cons :: Code.code n
private def edges (es : List (ℕ × ℕ)) : List Sym := es.flatMap fun e => .cons :: Code.code e
private def unary (n : ℕ) := List.replicate n Sym.one

def graphFields (slots : Fin 5 → K) (v u : List ℕ) (es : List (ℕ × ℕ)) (k p : ℕ) : List (Field K) :=
  [⟨slots 0,.nil,vertices v⟩,⟨slots 1,.nil,vertices u⟩,⟨slots 2,.nil,edges es⟩,
   ⟨slots 3,.stop,unary k⟩,⟨slots 4,.stop,unary p⟩]

theorem graphFields_word (slots : Fin 5 → K) (v u : List ℕ) (es : List (ℕ × ℕ)) (k p : ℕ) :
    words (graphFields slots v u es k p) = Code.code (v,u,es,k,p) := by
  change _ = (vertices v ++ [.nil]) ++ ((vertices u ++ [.nil]) ++
    ((edges es ++ [.nil]) ++ ((unary k ++ [.stop]) ++ (unary p ++ [.stop]))))
  simp [words,graphFields,Field.word,List.append_assoc]

theorem graphFields_valid (slots : Fin 5 → K) (v u : List ℕ) (es : List (ℕ × ℕ)) (k p : ℕ) :
    ∀ f ∈ graphFields slots v u es k p, f.term ∉ f.data := by
  have nn (n : ℕ) : Sym.nil ∉ Code.code n := by
    change Sym.nil ∉ List.replicate n Sym.one ++ [Sym.stop]
    simp
  have ne (e : ℕ × ℕ) : Sym.nil ∉ Code.code e := by
    change Sym.nil ∉ Code.code e.1 ++ Code.code e.2
    simp [nn]
  intro f hf
  simp only [graphFields,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp [vertices,edges,unary,nn,ne]

end VHC.CutField

namespace VHC.CutField
open CookPvsNP

inductive Wire where
  | input | scratch | registered | pool | edges | budget | preferred
  deriving DecidableEq

instance : Fintype Wire where
  elems := {.input,.scratch,.registered,.pool,.edges,.budget,.preferred}
  complete := by intro j; cases j <;> simp

private def slot : Fin 5 → Wire := fun i => match i.val with
  | 0 => .registered | 1 => .pool | 2 => .edges | 3 => .budget | _ => .preferred

def splitGraph : StackProg Wire Sym := separate .input .scratch
  [(.registered,.nil),(.pool,.nil),(.edges,.nil),(.budget,.stop),(.preferred,.stop)]

def splitStore (v u : List ℕ) (es : List (ℕ × ℕ)) (k p : ℕ)
    (tailWord : List Sym) : Wire → List Sym
  | .input => tailWord
  | .scratch => []
  | .registered => Code.code v
  | .pool => Code.code u
  | .edges => Code.code es
  | .budget => Code.code k
  | .preferred => Code.code p

theorem splitGraph_exec (v u : List ℕ) (es : List (ℕ × ℕ)) (k p : ℕ) (tailWord : List Sym) :
    let w := Code.code (v,u,es,k,p)
    splitGraph.Exec (fun j => if j = .input then w ++ tailWord else [])
      (splitStore v u es k p tailWord) (6*w.length+16) := by
  let fs := graphFields slot v u es k p
  let w := Code.code (v,u,es,k,p)
  let st := fun j : Wire => if j = .input then w ++ tailWord else []
  have good : ∀ f ∈ fs, Wire.input ≠ f.target ∧ Wire.scratch ≠ f.target ∧ f.term ∉ f.data := by
    intro f hf
    have hd := graphFields_valid slot v u es k p f hf
    refine ⟨?_,?_,hd⟩ <;> simp only [fs,graphFields,List.mem_cons,List.not_mem_nil,or_false] at hf <;>
      rcases hf with rfl | rfl | rfl | rfl | rfl <;> (intro e; cases e)
  have run := separate_exec Wire.input Wire.scratch (by decide) fs good tailWord st
    (by simp [st,w,fs,graphFields_word]) (by rfl)
  have store_eq : place .input tailWord st fs = splitStore v u es k p tailWord := by
    funext j
    cases j <;> first | rfl | (change _ ++ [] = _; rw [List.append_nil]; rfl)
  have count (l : List (Field Wire)) : steps l + 2 = 6*(words l).length+3*l.length+3 := by
    induction l with
    | nil => rfl
    | cons f l ih =>
      simp only [steps,List.map_cons,List.sum_cons] at ih ⊢
      simp only [words,List.flatMap_cons,List.length_append,Field.word,List.length_cons,
        List.length_nil,Nat.mul_add] at *
      omega
  have hc := count fs
  rw [show words fs = w from graphFields_word ..] at hc
  have hlen : fs.length = 5 := rfl
  rw [hlen] at hc
  rw [store_eq,show steps fs = 6*w.length+16 by omega] at run
  exact run

end VHC.CutField

namespace VHC.CutField
open CookPvsNP
variable {K : Type} [DecidableEq K]

private theorem firstDelim {d : Sym} (w : List Sym) (h : d ∈ w) :
    ∃ a b : List Sym, d ∉ a ∧ w = a ++ d :: b := by
  induction w with
  | nil => simp at h
  | cons x xs ih =>
    by_cases e : x = d
    · exact ⟨[], xs, by simp, by simp [e]⟩
    · obtain ⟨a,b,ha,hb⟩ := ih (by simpa [Ne.symm e] using h)
      exact ⟨x::a,b,by simp [Ne.symm e,ha],by simp [hb]⟩

theorem cut_clock (i j o : K) (hij : i ≠ j) (hio : i ≠ o) (hjo : j ≠ o)
    (d : Sym) (st : K → List Sym) (hj : st j = []) :
    ∃ t n, (cut i j o d).Exec st t n ∧ t j = [] ∧
      n + 6*(t i).length ≤ 6*(st i).length+5 := by
  by_cases hd : d ∈ st i
  · obtain ⟨a,b,ha,he⟩ := firstDelim _ hd
    refine ⟨_,_,cut_at i j o hij hio hjo st d a ha b he hj,?_,?_⟩
    · simp [hjo,Ne.symm hij,hj]
    · simp [hio,he,Nat.mul_add]; omega
  · refine ⟨_,_,missing_at i j o hij hio hjo st d hd hj,?_,?_⟩
    · simp [hjo,Ne.symm hij,hj]
    · simp [hio]

theorem separate_clock (i j : K) (hij : i ≠ j) (fs : List (K × Sym))
    (legal : ∀ f ∈ fs, i ≠ f.1 ∧ j ≠ f.1) (st : K → List Sym) (hj : st j = []) :
    ∃ t n, (separate i j fs).Exec st t n ∧ t j = [] ∧
      n + 6*(t i).length ≤ 6*(st i).length+6*fs.length+1 := by
  induction fs generalizing st with
  | nil => exact ⟨st,1,StackProg.Exec.act (fun _ _ => StackAct.keep) st,hj,by simp; omega⟩
  | cons f fs ih =>
    have hl := legal f (by simp)
    obtain ⟨t,n,ht,hj',hn⟩ := cut_clock i j f.1 hij hl.1 hl.2 f.2 st hj
    obtain ⟨u,k,hk,hj'',hc⟩ := ih (fun g h => legal g (List.mem_cons_of_mem _ h)) t hj'
    exact ⟨u,_,StackProg.Exec.seq ht hk,hj'',by simp only [List.length_cons]; omega⟩

end VHC.CutField

namespace VHC.CutField
open CookPvsNP

private theorem final_unique {K A : Type} {p : StackProg K A} {s t : K → List A} {n : ℕ}
    (h : p.Exec s t n) : ∀ {u m}, p.Exec s u m → t = u := by
  induction h with
  | act => intro u m hu; cases hu; rfl
  | seq _ _ ih₁ ih₂ =>
    intro u m hu
    cases hu with
    | seq h₁ h₂ => cases ih₁ h₁; exact ih₂ h₂
  | branchTrue test _ ih =>
    intro u m hu
    cases hu with
    | branchTrue _ h => exact ih h
    | branchFalse bad _ => simp_all
  | branchFalse test _ ih =>
    intro u m hu
    cases hu with
    | branchTrue bad _ => simp_all
    | branchFalse _ h => exact ih h
  | loopFalse test =>
    intro u m hu
    cases hu with
    | loopFalse => rfl
    | loopTrue bad _ _ => simp_all
  | loopTrue test _ _ ih₁ ih₂ =>
    intro u m hu
    cases hu with
    | loopFalse bad => simp_all
    | loopTrue _ h₁ h₂ => cases ih₁ h₁; exact ih₂ h₂

private theorem clock (w : List Sym) :
    ∃ t n, splitGraph.Exec (fun j => if j = .input then w else []) t n ∧ n ≤ 6*w.length+31 := by
  let fs : List (Wire × Sym) := [(.registered,.nil),(.pool,.nil),(.edges,.nil),(.budget,.stop),(.preferred,.stop)]
  have good : ∀ f ∈ fs, Wire.input ≠ f.1 ∧ Wire.scratch ≠ f.1 := by
    intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨t,n,hr,_,hb⟩ := separate_clock Wire.input Wire.scratch (by decide) fs good
    (fun j => if j = .input then w else []) (by rfl)
  refine ⟨t,n,hr,?_⟩
  simp [fs] at hb
  omega

/-- Every graph field is accessible to a Cook transducer. A trailing word
is allowed, and all inputs, including truncated ones, satisfy the clock. -/
theorem split_polytime (o : Wire) :
    ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
      ∀ (v u : List ℕ) (es : List (ℕ × ℕ)) (k p : ℕ) (z : List Sym),
        f (Code.code (v,u,es,k,p) ++ z) = splitStore v u es k p z o := by
  classical
  let f := fun w => (clock w).choose o
  refine ⟨f,?_,?_⟩
  · obtain ⟨e,he⟩ := polynomial_absorb 6 1 31
    apply stack_program_polytime splitGraph Wire.input o f e
    intro w
    obtain ⟨n,hn,hb⟩ := (clock w).choose_spec
    exact ⟨_,n,le_trans hb (le_trans (by simp only [pow_one]; omega) (he w.length)),hn,rfl⟩
  · intro v u es k p z
    let w := Code.code (v,u,es,k,p) ++ z
    obtain ⟨n,hr,_⟩ := (clock w).choose_spec
    exact congrFun (final_unique hr (splitGraph_exec v u es k p z)) o

theorem graph_projections : ∃ a b c d e : List VHC.Sym → List VHC.Sym,
    CookPvsNP.PolyTimeComputable a ∧ CookPvsNP.PolyTimeComputable b ∧
    CookPvsNP.PolyTimeComputable c ∧ CookPvsNP.PolyTimeComputable d ∧ CookPvsNP.PolyTimeComputable e ∧
    ∀ (v u : List ℕ) (es : List (ℕ × ℕ)) (k p : ℕ) (z : List VHC.Sym),
      let w := VHC.Code.code (v,u,es,k,p) ++ z
      a w = VHC.Code.code v ∧ b w = VHC.Code.code u ∧ c w = VHC.Code.code es ∧
        d w = VHC.Code.code k ∧ e w = VHC.Code.code p := by
  obtain ⟨a,ha,ea⟩ := split_polytime .registered
  obtain ⟨b,hb,eb⟩ := split_polytime .pool
  obtain ⟨c,hc,ec⟩ := split_polytime .edges
  obtain ⟨d,hd,ed⟩ := split_polytime .budget
  obtain ⟨e,he,ee⟩ := split_polytime .preferred
  refine ⟨a,b,c,d,e,ha,hb,hc,hd,he,?_⟩
  intro v u es k p z
  exact ⟨ea ..,eb ..,ec ..,ed ..,ee ..⟩

end VHC.CutField
open VHC.CutField
theorem solution : ∃ a b c d e : List VHC.Sym → List VHC.Sym,
    CookPvsNP.PolyTimeComputable a ∧ CookPvsNP.PolyTimeComputable b ∧
    CookPvsNP.PolyTimeComputable c ∧ CookPvsNP.PolyTimeComputable d ∧ CookPvsNP.PolyTimeComputable e ∧
    ∀ (v u : List ℕ) (es : List (ℕ × ℕ)) (k p : ℕ) (z : List VHC.Sym),
      let w := VHC.Code.code (v,u,es,k,p) ++ z
      a w = VHC.Code.code v ∧ b w = VHC.Code.code u ∧ c w = VHC.Code.code es ∧
        d w = VHC.Code.code k ∧ e w = VHC.Code.code p := graph_projections
