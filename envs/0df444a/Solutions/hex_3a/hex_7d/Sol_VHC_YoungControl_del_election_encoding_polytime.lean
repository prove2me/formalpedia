-- Prove2me | solution 1 for VHC.YoungControl.del_election_encoding_polytime
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-03T21:07:23.432983+00:00
-- url     : https://prove2.me/submissions/a2905506-1009-41f0-a21f-002650c3170e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_bc.hex_7b.Thm_CookPvsNP_stack_copy
import Definitions.hex_69.hex_ed.Def_VHC_YoungGraphElection
import Definitions.hex_dc.hex_7d.Def_VHC_Elections
import Theorems.hex_e4.hex_0f.Thm_CookPvsNP_stack_transfer
import Definitions.hex_cc.hex_95.Def_CookPvsNP_StackProgram
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Theorems.hex_1a.hex_6b.Thm_CookPvsNP_stack_basic_macros
import Theorems.hex_10.hex_71.Thm_CookPvsNP_stack_program_polytime
import Theorems.hex_87.hex_40.Thm_CookPvsNP_polynomial_absorb
import Theorems.hex_7c.hex_b8.Thm_VHC_YoungControl_add_election_encoding_polytime
import Theorems.hex_02.hex_8c.Thm_CookPvsNP_polyTimeComputable_comp


namespace VHC.YoungControl

def asAddition (x : GraphDelInput) : MemberAddInput :=
  (x.1,[],x.2.1,x.2.2.1,x.2.2.2)

def asDeletion (x : GraphAddElection) : GraphDelElection :=
  let (C,R,_,k,p) := x
  (C,R,min k (R.length / 3 - 1),p)

private theorem clone_length (N off : ℕ) (R : List (List ℕ)) :
    (cloneBallots N off R).length = R.length := by simp [cloneBallots]

/-- The registered list in the empty-pool construction has exactly 3(n+1)
ballots. Its length recovers the distinct-vertex count used by the deletion
budget, even when the input graph's vertex list has repetitions. -/
theorem addition_to_deletion (x : GraphDelInput) :
    asDeletion (graphAddElection (asAddition x)) = graphDelElection x := by
  obtain ⟨V,E,k,p⟩ := x
  change asDeletion (graphAddElection (V,[],E,k,p)) = graphDelElection (V,E,k,p)
  unfold graphAddElection graphDelElection
  dsimp only
  by_cases h : (∀ e ∈ E, e.1 ≠ e.2) ∧ p ∈ V
  · rw [if_pos h,if_pos h]
    change asDeletion (graphElection V.eraseDups [] E k p) =
      ((graphElection V.eraseDups [] E (min k V.eraseDups.length) p).1,
       (graphElection V.eraseDups [] E (min k V.eraseDups.length) p).2.1,
       min k V.eraseDups.length,0)
    have len : (graphElection V.eraseDups [] E k p).2.1.length = 3*(V.eraseDups.length+1) := by
      simp [graphElection,clone_length,Nat.mul_add] <;> omega
    change (_,_,min k ((graphElection V.eraseDups [] E k p).2.1.length/3-1),0) = _
    rw [len,show 3*(V.eraseDups.length+1)/3-1 = V.eraseDups.length by omega]
    rfl
  · rw [if_neg h,if_neg h]
    rfl

theorem addition_shape (x : GraphDelInput) :
    let y := graphAddElection (asAddition x)
    y.2.2.1 = [] ∧ y.2.1.length % 3 = 0 := by
  obtain ⟨V,E,k,p⟩ := x
  change (graphAddElection (V,[],E,k,p)).2.2.1 = [] ∧ (graphAddElection (V,[],E,k,p)).2.1.length % 3 = 0
  unfold graphAddElection
  dsimp only
  split
  · change (graphElection V.eraseDups [] E k p).2.2.1 = [] ∧ (graphElection V.eraseDups [] E k p).2.1.length % 3 = 0
    refine ⟨rfl,?_⟩
    simp [graphElection,clone_length,Nat.mul_add] <;> omega
  · decide

end VHC.YoungControl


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


namespace VHC.StackFrame
open CookPvsNP
variable {L K A : Type}

/-- Run a stack program on the right register bank, preserving the left bank. -/
def right : StackProg K A → StackProg (L ⊕ K) A
  | .act f => .act fun h => Sum.elim (fun _ => .keep) (f (fun k => h (.inr k)))
  | .seq p q => .seq (right p) (right q)
  | .branch c p q => .branch (fun h => c (fun k => h (.inr k))) (right p) (right q)
  | .loop c p => .loop (fun h => c (fun k => h (.inr k))) (right p)

theorem right_exec (bank : L → List A) {p : StackProg K A} {s t : K → List A} {n : ℕ}
    (run : p.Exec s t n) : (right p).Exec (Sum.elim bank s) (Sum.elim bank t) n := by
  induction run with
  | act f s =>
    let g := fun (h : L ⊕ K → Option A) => Sum.elim (fun _ : L => StackAct.keep) (f (fun k => h (.inr k)))
    change (StackProg.act g).Exec (Sum.elim bank s) (Sum.elim bank (StackProg.applyAct f s)) 1
    convert StackProg.Exec.act g (Sum.elim bank s) using 1
    funext j; cases j <;> rfl
  | seq _ _ ih jh => exact .seq ih jh
  | branchTrue h _ ih => exact .branchTrue h ih
  | branchFalse h _ ih => exact .branchFalse h ih
  | loopFalse h => exact .loopFalse h
  | loopTrue h _ _ ih jh => exact .loopTrue h ih jh

/-- Run a stack program on the left register bank, preserving the left bank. -/
def left : StackProg K A → StackProg (K ⊕ L) A
  | .act f => .act fun h => Sum.elim (f (fun k => h (.inl k))) (fun _ => .keep)
  | .seq p q => .seq (left p) (left q)
  | .branch c p q => .branch (fun h => c (fun k => h (.inl k))) (left p) (left q)
  | .loop c p => .loop (fun h => c (fun k => h (.inl k))) (left p)

theorem left_exec (bank : L → List A) {p : StackProg K A} {s t : K → List A} {n : ℕ}
    (run : p.Exec s t n) : (left p).Exec (Sum.elim s bank) (Sum.elim t bank) n := by
  induction run with
  | act f s =>
    let g := fun (h : K ⊕ L → Option A) => Sum.elim (f (fun k => h (.inl k))) (fun _ : L => StackAct.keep)
    change (StackProg.act g).Exec (Sum.elim s bank) (Sum.elim (StackProg.applyAct f s) bank) 1
    convert StackProg.Exec.act g (Sum.elim s bank) using 1
    funext j; cases j <;> rfl
  | seq _ _ ih jh => exact .seq ih jh
  | branchTrue h _ ih => exact .branchTrue h ih
  | branchFalse h _ ih => exact .branchFalse h ih
  | loopFalse h => exact .loopFalse h
  | loopTrue h _ _ ih jh => exact .loopTrue h ih jh

theorem final_unique {K A : Type} {p : StackProg K A} {s t : K → List A} {n : ℕ}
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

end VHC.StackFrame


namespace VHC.CookScan
open CookPvsNP
variable {A Q : Type} [Fintype Q] (D : DFA A Q)

noncomputable abbrev machine : TM A := by
  classical
  exact {
    Q := Q ⊕ Bool
    q₀ := Sum.inl D.start
    qaccept := Sum.inr true
    qreject := Sum.inr false
    accept_ne_reject := by simp
    δ := fun q a => match q, a with
      | .inl p, some x => (.inl (D.step p x), some x, .right)
      | .inl p, none => (.inr (decide (p ∈ D.accept)), none, .right)
      | .inr b, t => (.inr b, t, .right)
  }

def cfg (q : Q) (left : List (Option A)) (xs : List A) :
    Cfg A (Q ⊕ Bool) :=
  ⟨.inl q, left, (xs.map some).headD none, (xs.map some).tail⟩

open Classical in
theorem scan (q : Q) (l : List (Option A)) (xs : List A) :
    ((machine D).run (xs.length + 1) (cfg q l xs)).state =
      Sum.inr (decide (D.evalFrom q xs ∈ D.accept)) := by
  classical
  induction xs generalizing q l with
  | nil => by_cases h : q ∈ D.accept <;> simp [cfg, TM.run, TM.step, TM.IsHalting, machine,h]
  | cons x xs ih =>
    unfold TM.run
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : (machine D).step (cfg q l (x :: xs)) = cfg (D.step q x) (some x :: l) xs := by
      simp [TM.step, TM.IsHalting, cfg, machine]
    rw [e]
    exact ih (D.step q x) (some x :: l)

theorem stable {Γ : Type} (M : TM Γ) (c : Cfg Γ M.Q) (h : M.IsHalting c) (n : ℕ) :
    M.run n c = c := by
  apply Function.iterate_fixed
  simp [TM.step, h]

theorem acceptsAt {Γ : Type} (M : TM Γ) (x : List Γ) (t : ℕ) (h : M.HaltsWithin t x) :
    M.Accepts x ↔ (M.run t (M.init x)).state = M.qaccept := by
  refine ⟨?_, fun e => ⟨t,e⟩⟩
  rintro ⟨n,hn⟩
  rcases le_total n t with hnt | htn
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hnt
    rw [Nat.add_comm, TM.run, Function.iterate_add_apply]
    exact (congrArg Cfg.state (stable M _ (Or.inl hn) d)).trans hn
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le htn
    rw [Nat.add_comm, TM.run, Function.iterate_add_apply] at hn
    exact (congrArg Cfg.state (stable M _ h d)).symm.trans hn

theorem dfa_in_P [Fintype A] : (D.accepts : Lang A) ∈ P A := by
  classical
  refine ⟨A, inferInstance, Function.Embedding.refl A, machine D, 1, ?_, ?_⟩
  · intro w
    simp only [pow_one, Function.Embedding.coe_refl, List.map_id_fun]
    have hs := scan D D.start [] w
    change (machine D).IsHalting ((machine D).run (w.length + 1) (cfg D.start [] w))
    unfold TM.IsHalting
    rw [hs]
    by_cases h : D.evalFrom D.start w ∈ D.accept <;> simp [h, machine]
  · intro w
    simp only [Function.Embedding.coe_refl, List.map_id_fun]
    have hs := scan D D.start [] w
    change ((machine D).run (w.length + 1) ((machine D).init w)).state = _ at hs
    have hh : (machine D).HaltsWithin (w.length + 1) w := by
      unfold TM.HaltsWithin TM.IsHalting
      rw [hs]
      by_cases h : D.evalFrom D.start w ∈ D.accept <;> simp [h, machine]
    change D.evalFrom D.start w ∈ D.accept ↔ (machine D).Accepts w
    rw [acceptsAt _ _ _ hh, hs]
    change _ ↔ Sum.inr (α := Q) _ = .inr true
    simp

end VHC.CookScan


namespace VHC.CodeScan
open CookPvsNP
abbrev L := Lang Sym
def pref {α : Type} [Code α] (K : L) : L :=
  {s | ∃ (a : α) (t : List Sym), t ∈ K ∧ s = Code.code a ++ t}

-- A step either rejects, finishes the current field, or requests its next symbol.
abbrev Next (Q : Type) := Option (Option Q)
def rest {Q : Type} (D : Q → L → L) (r : Next Q) (K : L) : L :=
  match r with
  | none => ∅
  | some none => K
  | some (some q) => D q K

structure Reader (α : Type) [Code α] where
  Q : Type
  [fin : Fintype Q]
  start : Q
  step : Q → Sym → Next Q
  den : Q → L → L
  initial : ∀ K, den start K = pref (α := α) K
  empty : ∀ q K, [] ∉ den q K
  deriv : ∀ q a K s, a :: s ∈ den q K ↔ s ∈ rest den (step q a) K

attribute [instance] Reader.fin

private theorem nz : Code.code (0 : ℕ) = [Sym.stop] := rfl
private theorem ns (n : ℕ) : Code.code (n+1) = Sym.one :: Code.code n := by
  change List.replicate (n+1) Sym.one ++ [Sym.stop] = _
  rw [List.replicate_succ]; rfl

def natural : Reader ℕ where
  Q := Unit
  start := ()
  step _ a := match a with
    | .one => some (some ())
    | .stop => some none
    | _ => none
  den _ K := pref (α := ℕ) K
  initial _ := rfl
  empty _ K := by rintro ⟨n,t,_,h⟩; cases n <;> simp [nz,ns] at h
  deriv _ a K s := by
    constructor
    · rintro ⟨n,t,ht,h⟩
      cases n with
      | zero => simp [nz] at h; obtain ⟨rfl,rfl⟩ := h; exact ht
      | succ n => simp [ns] at h; obtain ⟨rfl,rfl⟩ := h; exact ⟨n,t,ht,rfl⟩
    · cases a with
      | one => rintro ⟨n,t,ht,rfl⟩; exact ⟨n+1,t,ht,by simp [ns]⟩
      | stop => intro h; exact ⟨0,s,h,rfl⟩
      | cons | nil => exact False.elim

private def route {Q R : Type} (f : Q → R) (done_ : Next R) : Next Q → Next R
  | none => none
  | some none => done_
  | some (some q) => some (some (f q))

def pair {α β : Type} [Code α] [Code β] (p : Reader α) (r : Reader β) : Reader (α × β) where
  Q := p.Q ⊕ r.Q
  start := .inl p.start
  step q a := match q with
    | .inl i => route Sum.inl (some (some (.inr r.start))) (p.step i a)
    | .inr j => route Sum.inr (some none) (r.step j a)
  den q K := match q with
    | .inl i => p.den i (r.den r.start K)
    | .inr j => r.den j K
  initial K := by
    change p.den p.start (r.den r.start K) = _
    rw [p.initial,r.initial]
    ext s
    constructor
    · rintro ⟨a,_,⟨b,t,ht,rfl⟩,rfl⟩
      exact ⟨(a,b),t,ht,(List.append_assoc ..).symm⟩
    · rintro ⟨⟨a,b⟩,t,ht,rfl⟩
      exact ⟨a,_,⟨b,t,ht,rfl⟩,List.append_assoc ..⟩
  empty q K := by cases q with | inl i => exact p.empty _ _ | inr j => exact r.empty _ _
  deriv q a K s := by
    cases q with
    | inl i =>
      refine (p.deriv i a _ _).trans ?_
      rcases e : p.step i a with _ | (_ | j) <;> simp [e,route,rest]
    | inr i =>
      refine (r.deriv i a _ _).trans ?_
      rcases e : r.step i a with _ | (_ | j) <;> simp [e,route,rest]

private theorem ln {α : Type} [Code α] : Code.code ([] : List α) = [Sym.nil] := rfl
private theorem lc {α : Type} [Code α] (x : α) (xs : List α) :
    Code.code (x::xs) = Sym.cons :: (Code.code x ++ Code.code xs) := by
  change ((x::xs).flatMap _ ++ [Sym.nil]) = _
  simp [List.append_assoc]; rfl

def list {α : Type} [Code α] (p : Reader α) : Reader (List α) where
  Q := Option p.Q
  start := none
  step q a := match q with
    | some i => route some (some (some none)) (p.step i a)
    | none => match a with
      | .nil => some none
      | .cons => some (some (some p.start))
      | _ => none
  den q K := match q with
    | none => pref (α := List α) K
    | some i => p.den i (pref (α := List α) K)
  initial _ := rfl
  empty q K := by
    cases q with
    | some i => exact p.empty _ _
    | none => rintro ⟨xs,t,ht,h⟩; cases xs <;> simp [ln,lc] at h
  deriv q a K s := by
    cases q with
    | some i =>
      refine (p.deriv i a _ _).trans ?_
      rcases e : p.step i a with _ | (_ | j) <;> simp [e,route,rest]
    | none =>
      constructor
      · rintro ⟨xs,t,ht,h⟩
        cases xs with
        | nil => simp [ln] at h; obtain ⟨rfl,rfl⟩ := h; exact ht
        | cons x xs =>
          simp [lc,List.append_assoc] at h
          obtain ⟨rfl,rfl⟩ := h
          change _ ∈ p.den p.start _
          rw [p.initial]
          exact ⟨x,_,⟨xs,t,ht,rfl⟩,rfl⟩
      · cases a with
        | nil => intro h; exact ⟨[],s,h,rfl⟩
        | cons =>
          change s ∈ p.den p.start _ → _
          rw [p.initial]
          rintro ⟨x,_,⟨xs,t,ht,rfl⟩,rfl⟩
          exact ⟨x::xs,t,ht,by simp [lc,List.append_assoc]⟩
        | one | stop => exact False.elim

def dfa {α : Type} [Code α] (p : Reader α) : DFA Sym (Next p.Q) where
  start := some (some p.start)
  step q a := match q with
    | some (some i) => p.step i a
    | _ => none
  accept := {some none}

theorem dfa_codes {α : Type} [Code α] (p : Reader α) :
    Set.range (Code.code (α := α)) = ((dfa p).accepts : Lang Sym) := by
  let D := dfa p
  have spec (s : List Sym) (q : Next p.Q) :
      D.evalFrom q s ∈ D.accept ↔ s ∈ rest p.den q {[]} := by
    induction s generalizing q with
    | nil =>
      rcases q with _ | (_ | i) <;> simp [D,dfa,rest,p.empty]
    | cons a s ih =>
      rw [DFA.evalFrom_cons,ih]
      rcases q with _ | (_ | i)
      · simp [D,dfa,rest]
      · simp [D,dfa,rest]
      · exact (p.deriv i a _ _).symm
  have eqn : Set.range (Code.code (α := α)) = (D.accepts : Lang Sym) := by
    ext s
    change (∃ x, Code.code x = s) ↔ D.evalFrom (some (some p.start)) s ∈ D.accept
    rw [spec]
    change _ ↔ s ∈ p.den p.start _
    rw [p.initial]
    simp [pref,eq_comm]
  exact eqn

theorem codes_in_P {α : Type} [Code α] (p : Reader α) :
    Set.range (Code.code (α := α)) ∈ P Sym := by
  rw [dfa_codes p]
  exact CookScan.dfa_in_P _

/-- Type-directed compilation for the schemas used by the election reductions. -/
class HasReader (α : Type) [Code α] where
  reader : Reader α

instance : HasReader ℕ := ⟨natural⟩
instance {α β : Type} [Code α] [Code β] [HasReader α] [HasReader β] : HasReader (α × β) :=
  ⟨pair HasReader.reader HasReader.reader⟩
instance {α : Type} [Code α] [HasReader α] : HasReader (List α) := ⟨list HasReader.reader⟩

theorem validCodes {α : Type} [Code α] [HasReader α] :
    Set.range (Code.code (α := α)) ∈ P Sym := codes_in_P HasReader.reader

theorem memberAddCodes :
    Set.range (Code.code (α := List ℕ × List ℕ × List (ℕ × ℕ) × ℕ × ℕ)) ∈ P Sym :=
  validCodes

end VHC.CodeScan


namespace VHC.StackGuard
open CookPvsNP
variable {K Q : Type} [DecidableEq K] [DecidableEq Q]

abbrev Bank (Q : Type) := Option Q
abbrev Key (Q K : Type) := Bank Q ⊕ K
private abbrev rev : Key Q K := .inl none
private abbrev mark (q : Q) : Key Q K := .inl (some q)

private def bank (q : Q) (r : List Sym) : Bank Q → List Sym
  | none => r
  | some j => if j = q then [.one] else []

private def config (i : K) (q : Q) (r s : List Sym) : Key Q K → List Sym :=
  Sum.elim (bank q r) (fun j => if j = i then s else [])

private noncomputable def advance (D : DFA Sym Q) (i : K) (h : Key Q K → Option Sym) :
    Key Q K → StackAct Sym := by
  classical
  exact fun j => match j with
    | .inr x => if x = i then .pop else .keep
    | .inl none => match h (.inr i) with | some a => .push a | none => .keep
    | .inl (some t) =>
      if ∃ q a, h (mark q) = some .one ∧ h (.inr i) = some a ∧ D.step q a = t then
        if (h (mark t)).isSome then .keep else .push .one
      else .pop

private theorem advance_exec (D : DFA Sym Q) (i : K) (q : Q) (a : Sym) (s r : List Sym) :
    (StackProg.act (advance D i)).Exec (config i q r (a::s)) (config i (D.step q a) (a::r) s) 1 := by
  classical
  convert StackProg.Exec.act (advance D i) (config i q r (a::s)) using 1
  funext j
  rcases j with (_ | t) | x
  · simp [StackProg.applyAct,advance,config,bank,StackAct.apply]
  · have transition : (∃ q' a', ((config i q r (a::s)) (mark q')).head? = some .one ∧
        ((config i q r (a::s)) (.inr i)).head? = some a' ∧ D.step q' a' = t) ↔ D.step q a = t := by
      simp [config,bank,mark,apply_ite]
    simp only [StackProg.applyAct,advance,transition]
    by_cases new : D.step q a = t
    · rw [if_pos new]
      subst t
      by_cases old : D.step q a = q <;> simp [config,bank,mark,StackAct.apply,old]
    · rw [if_neg new]
      by_cases old : t = q <;> simp only [config,bank,Sum.elim_inl,if_neg (Ne.symm new),StackAct.apply] <;> simp [old]
  · by_cases h : x = i <;> simp [StackProg.applyAct,config,advance,h,StackAct.apply]

private noncomputable def scan (D : DFA Sym Q) (i : K) : StackProg (Key Q K) Sym :=
  .loop (fun h => (h (.inr i)).isSome) (.act (advance D i))

private theorem scan_exec (D : DFA Sym Q) (i : K) (s : List Sym) (q : Q) (r : List Sym) :
    (scan D i).Exec (config i q r s) (config i (D.evalFrom q s) (s.reverse ++ r) []) (3*s.length+1) := by
  induction s generalizing q r with
  | nil =>
    simpa [scan] using (StackProg.Exec.loopFalse (p := .act (advance D i))
      (test := fun h => (h (.inr i)).isSome) (s := config i q r []) (by simp [config]))
  | cons a s ih =>
    have h := StackProg.Exec.loopTrue (test := fun h : Key Q K → Option Sym => (h (.inr i)).isSome)
      (by simp [config]) (advance_exec D i q a s r) (ih (D.step q a) (a::r))
    simpa [scan,DFA.evalFrom_cons,List.append_assoc,Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h



private noncomputable def accepts (D : DFA Sym Q) (h : Key Q K → Option Sym) : Bool := by
  classical
  exact decide (∃ q ∈ D.accept, h (mark q) = some .one)

private noncomputable def wrapper (D : DFA Sym Q) (i : K) (p : StackProg K Sym) :
    StackProg (Key Q K) Sym :=
  .seq (pushProg (mark D.start) .one) <| .seq (scan D i) <|
    .seq (transferProg rev (fun j => decide (j = .inr i))) <|
    .branch (accepts D) (StackFrame.right p) (.act (fun _ _ => .keep))

private def start (i : K) (w : List Sym) (j : K) := if j = i then w else []

/-- A polynomial source clock is required only on the DFA language.
The compiled Cook machine halts on all strings and returns the empty word
outside that language. -/
theorem guarded_polytime [Fintype K] [Fintype Q] (D : DFA Sym Q) (i o : K) (hio : o ≠ i)
    (p : StackProg K Sym) (f : List Sym → List Sym) (C d : ℕ)
    (spec : ∀ w ∈ D.accepts, ∃ t n, p.Exec (start i w) t n ∧ t o = f w ∧
      n ≤ C*(w.length+1)^d) :
    ∃ g : List Sym → List Sym, PolyTimeComputable g ∧
      (∀ w ∈ D.accepts, g w = f w) ∧ (∀ w ∉ D.accepts, g w = []) := by
  classical
  let g := fun w => if w ∈ D.accepts then f w else []
  refine ⟨g,?_,fun w hw => if_pos hw,fun w hw => if_neg hw⟩
  obtain ⟨e,he⟩ := polynomial_absorb (C+6) (d+1) 10
  apply stack_program_polytime (wrapper D i p) (.inr i) (.inr o) g e
  intro w
  let init := fun j : Key Q K => if j = .inr i then w else []
  let q := D.evalFrom D.start w
  let bank' := bank q []
  let ready := config i q [] w
  have prep := (stack_basic_macros (mark D.start) init).1 Sym.one
  have ep : Function.update init (mark D.start) (.one :: init (mark D.start)) =
      config i D.start [] w := by
    funext j; rcases j with (_ | j) | j
    · rfl
    · by_cases h : j = D.start <;> simp [config,bank,init,mark,Function.update,h]
    · simp [config,init,mark,Function.update]
  rw [ep] at prep
  have sc := scan_exec D i w D.start []
  simp only [List.append_nil] at sc
  let mid := config i q w.reverse []
  have tr := stack_transfer rev (fun j : Key Q K => decide (j = .inr i)) mid
  have et : transferStore rev (fun j : Key Q K => decide (j = .inr i)) mid = ready := by
    funext j; rcases j with (_ | j) | j
    · rfl
    · rfl
    · by_cases h : j = i <;> simp [mid,ready,config,bank,transferStore,rev,h]
  rw [et,show (mid rev).length = w.length by simp [mid,config,rev,bank]] at tr
  have acc : accepts D (fun j => (ready j).head?) = true ↔ w ∈ D.accepts := by
    change _ ↔ q ∈ D.accept
    simp [accepts,ready,config,bank,mark,apply_ite]
  have pow1 : w.length+1 ≤ (w.length+1)^(d+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < w.length+1) (by omega : 1 ≤ d+1)
  have powd := Nat.pow_le_pow_right (by omega : 0 < w.length+1) (by omega : d ≤ d+1)
  have bound (n : ℕ) (hn : n ≤ C*(w.length+1)^d+1) :
      1+1+(3*w.length+1+1+(3*w.length+1+1+(1+n))) ≤ w.length^e+e := by
    apply le_trans _ (he w.length)
    have hm := Nat.mul_le_mul_left C powd
    rw [Nat.add_mul] <;> omega
  by_cases h : w ∈ D.accepts
  · obtain ⟨t,n,run,out,hn⟩ := spec w h
    have lifted := StackFrame.right_exec bank' run
    have br : (StackProg.branch (accepts D) (StackFrame.right p) (.act (fun _ _ => .keep))).Exec
        ready (Sum.elim bank' t) (1+n) := .branchTrue (acc.mpr h) lifted
    exact ⟨_,_,bound n (by omega),.seq prep (.seq sc (.seq tr br)),by simp [g,h,out]⟩
  · have br : (StackProg.branch (accepts D) (StackFrame.right p) (.act (fun _ _ => .keep))).Exec
        ready ready 2 := .branchFalse (by
          cases e : accepts D (fun j => (ready j).head?) with
          | false => rfl
          | true => exact False.elim (h (acc.mp e))) (StackProg.Exec.act _ ready)
    exact ⟨_,_,bound 1 (by omega),.seq prep (.seq sc (.seq tr br)),by simp [g,h,ready,config,hio]⟩

theorem compile_codes {α : Type} [Code α] [CodeScan.HasReader α] [Fintype K]
    (i o : K) (hio : o ≠ i) (p : StackProg K Sym) (out : α → List Sym) (C d : ℕ)
    (spec : ∀ x : α, ∃ t n, p.Exec (fun j => if j = i then Code.code x else []) t n ∧
      t o = out x ∧ n ≤ C*((Code.code x).length+1)^d) :
    ∃ g : List Sym → List Sym, PolyTimeComputable g ∧
      (∀ x, g (Code.code x) = out x) ∧ (∀ w, (¬ ∃ x : α, w = Code.code x) → g w = []) := by
  classical
  let D := CodeScan.dfa (CodeScan.HasReader.reader (α := α))
  have mem (w : List Sym) : w ∈ D.accepts ↔ ∃ x : α, Code.code x = w := by
    rw [← CodeScan.dfa_codes]; rfl
  let f := fun w => if h : ∃ x : α, Code.code x = w then out h.choose else []
  have correct (x : α) : f (Code.code x) = out x := by
    have hx : ∃ y : α, Code.code y = Code.code x := ⟨x,rfl⟩
    simp only [f,dif_pos hx]
    obtain ⟨t,n,hr,ho,_⟩ := spec hx.choose
    obtain ⟨t',n',hr',ho',_⟩ := spec x
    rw [hx.choose_spec] at hr
    rw [← ho,← ho',StackFrame.final_unique hr hr']
  obtain ⟨g,hp,yes,no⟩ := guarded_polytime D i o hio p f C d (by
    intro w hw
    obtain ⟨x,rfl⟩ := (mem w).mp hw
    rw [correct]
    obtain ⟨t,n,run,ho,ht⟩ := spec x
    refine ⟨t,n,?_,ho,ht⟩
    convert run using 1
    funext j; by_cases h : j = i <;> simp [start,h])
  refine ⟨g,hp,fun x => (yes _ ((mem _).mpr ⟨x,rfl⟩)).trans (correct x),?_⟩
  intro w hw
  apply no w
  intro hc
  obtain ⟨x,hx⟩ := (mem w).mp hc
  exact hw ⟨x,hx.symm⟩

end VHC.StackGuard


namespace VHC.YoungControl.DelBridge
open CookPvsNP

inductive Reg where | input | tmp | output | field
  deriving DecidableEq
open Reg
instance : Fintype Reg where
  elems := {input,tmp,output,field}
  complete := by intro j; cases j <;> simp

private def store (i t o f : List Sym) : Reg → List Sym
  | .input => i | .tmp => t | .output => o | .field => f

private def addPool : StackProg Reg Sym :=
  .seq (CutField.cut input tmp field .nil) <| .seq (pushProg input .nil) <|
    .seq (copyProg input output tmp) (copyProg field output tmp)

theorem asAddition_polytime :
    ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
      (∀ x : GraphDelInput, f (Code.code x) = Code.code (asAddition x)) ∧
      ∀ w, (¬ ∃ x : GraphDelInput, w = Code.code x) → f w = [] := by
  apply StackGuard.compile_codes input output (by decide) addPool _ 30 1
  rintro ⟨v,es,k,p⟩
  let s := Code.code (es,k,p)
  let data := v.flatMap (fun x => Sym.cons :: Code.code x)
  have enc : Code.code v = data ++ [Sym.nil] := rfl
  have hd : Sym.nil ∉ data := by
    have num (x : ℕ) : Sym.nil ∉ Code.code x := by change Sym.nil ∉ List.replicate x .one ++ [.stop]; simp
    simp [data,num]
  let initial := store (Code.code v ++ s) [] [] []
  let a := store s [] [] (Code.code v)
  let b := store (.nil :: s) [] [] (Code.code v)
  let c := store (.nil :: s) [] (.nil :: s) (Code.code v)
  have hc := CutField.cut_at input tmp field (by decide) (by decide) (by decide) initial .nil data hd s
    (by simp [initial,store,enc,List.append_assoc]) rfl
  have eqc : Function.update (Function.update initial input s) field (data ++ .nil :: initial field) = a := by
    funext j; cases j <;> rfl
  rw [eqc] at hc
  have hp := (stack_basic_macros input a).1 Sym.nil
  have eqp : Function.update a input (.nil :: a input) = b := by funext j; cases j <;> rfl
  rw [eqp] at hp
  have h₁ := stack_copy input output tmp (by decide) (by decide) (by decide) b rfl
  have e₁ : Function.update b output (b input ++ b output) = c := by
    funext j; cases j <;> first | rfl | exact List.append_nil _
  rw [e₁] at h₁
  have h₂ := stack_copy field output tmp (by decide) (by decide) (by decide) c rfl
  have run := StackProg.Exec.seq hc (.seq hp (.seq h₁ h₂))
  have ei : (fun j : Reg => if j = input then Code.code (v,es,k,p) else []) = initial := by
    funext j; cases j <;> rfl
  rw [ei]
  refine ⟨_,_,run,?_,?_⟩
  · rfl
  · have len : (Code.code (v,es,k,p)).length = data.length+1+s.length := by
      change (Code.code v ++ s).length = _
      simp [enc] <;> omega
    have lb : (b input).length = s.length+1 := rfl
    have lc : (c field).length = data.length+1 := by change (data ++ [Sym.nil]).length = _; simp
    rw [lb,lc,len,pow_one]
    omega

end VHC.YoungControl.DelBridge


namespace VHC.YoungControl.DelBridge.Post
open CookPvsNP
inductive R where | inp | rev | counter | tmp | budget | out
  deriving DecidableEq
open R
instance : Fintype R where
  elems := {inp,rev,counter,tmp,budget,out}
  complete := by intro j; cases j <;> simp

private def st (i d : List Sym) (n : ℕ) (b o : List Sym) : R → List Sym
  | .inp => i | .rev => d | .counter => List.replicate n .one
  | .tmp => [] | .budget => b | .out => o

private def reverseAct (h : R → Option Sym) : R → StackAct Sym
  | .inp => .pop
  | .rev => match h inp with | some a => .push a | none => .keep
  | .counter => if h inp = some .nil then .push .one else .keep
  | _ => .keep

private def copyCount : StackProg R Sym := .loop (fun h => (h inp).isSome) (.act reverseAct)

private theorem copyCount_exec (w d : List Sym) (n : ℕ) (b o : List Sym) :
    copyCount.Exec (st w d n b o) (st [] (w.reverse ++ d) (w.count .nil+n) b o) (3*w.length+1) := by
  induction w generalizing d n with
  | nil => simpa [copyCount] using (StackProg.Exec.loopFalse (test := fun h : R → Option Sym => (h inp).isSome)
      (p := .act reverseAct) (s := st [] d n b o) (by rfl))
  | cons a w ih =>
    let m := if a = Sym.nil then n+1 else n
    have atom : (StackProg.act reverseAct).Exec (st (a::w) d n b o) (st w (a::d) m b o) 1 := by
      convert StackProg.Exec.act reverseAct (st (a::w) d n b o) using 1
      funext j; cases j <;> cases a <;> simp [reverseAct,st,StackProg.applyAct,m,StackAct.apply,List.replicate_succ]
    have run := StackProg.Exec.loopTrue (test := fun h : R → Option Sym => (h inp).isSome)
      (by rfl) atom (ih (a::d) m)
    cases a <;> simpa [copyCount,List.append_assoc,List.count_cons,m,Nat.mul_add,Nat.add_assoc,
      Nat.add_comm,Nat.add_left_comm] using run

private def pops : ℕ → StackProg R Sym
  | 0 => .act (fun _ _ => .keep)
  | m+1 => .seq (popProg counter) (pops m)

private theorem pops_exec (m n : ℕ) (i d b o : List Sym) :
    (pops m).Exec (st i d n b o) (st i d (n-m) b o) (2*m+1) := by
  induction m generalizing n with
  | zero => exact StackProg.Exec.act (fun _ _ => StackAct.keep) _
  | succ m ih =>
    have h := (stack_basic_macros counter (st i d n b o)).2.1
    have he : Function.update (st i d n b o) counter ((st i d n b o counter).tail) = st i d (n-1) b o := by
      funext j; cases j <;> cases n <;> simp [st,Function.update,List.replicate_succ]
    rw [he] at h
    have run := StackProg.Exec.seq h (ih (n-1))
    rw [show n-(m+1) = n-1-m by omega,show 2*(m+1)+1=1+1+(2*m+1) by omega]
    exact run

private def unary (k : ℕ) := List.replicate k Sym.one ++ [.nil]

private def keepDigit : StackProg R Sym := .seq (pops 3) (.act (fun _ j => match j with
  | .budget => .pop | .out => .push .one | _ => .keep))

private def clipProg : StackProg R Sym :=
  .loop (fun h => (h counter).isSome && decide (h budget = some .one)) keepDigit

private theorem clip_exec (k n : ℕ) (i d o : List Sym) :
    let a := min k ((n+2)/3)
    ∃ n' b steps, steps ≤ 13*k+1 ∧ clipProg.Exec (st i d n (unary k) o)
      (st i d n' b (List.replicate a .one ++ o)) steps := by
  induction k generalizing n o with
  | zero =>
    exact ⟨n,unary 0,1,by decide,StackProg.Exec.loopFalse (by simp [st,unary])⟩
  | succ k ih =>
    cases n with
    | zero => exact ⟨0,unary (k+1),1,by omega,StackProg.Exec.loopFalse (by rfl)⟩
    | succ n =>
      let m := n+1-3
      have pop := pops_exec 3 (n+1) i d (unary (k+1)) o
      have atom : (StackProg.act fun (_ : R → Option Sym) j => match j with
          | .budget => .pop | .out => .push .one | _ => .keep).Exec
          (st i d m (unary (k+1)) o) (st i d m (unary k) (.one::o)) 1 := by
        convert StackProg.Exec.act _ (st i d m (unary (k+1)) o) using 1
        funext j; cases j <;> simp [st,unary,List.replicate_succ,StackProg.applyAct,StackAct.apply]
      obtain ⟨n',b,j,hj,rest⟩ := ih m (.one::o)
      have run := StackProg.Exec.loopTrue (test := fun h : R → Option Sym =>
        (h counter).isSome && decide (h budget = some .one))
        (by simp [st,unary,List.replicate_succ]) (.seq pop atom) rest
      have eq : min (k+1) ((n+1+2)/3) = min k ((m+2)/3)+1 := by dsimp [m] <;> omega
      refine ⟨n',b,1+(2*3+1+1+1)+1+j,by omega,?_⟩
      rw [eq,List.replicate_succ']
      simpa [List.append_assoc,clipProg,keepDigit] using run


private def postProg : StackProg R Sym :=
  .seq copyCount <| .seq (popProg rev) <| .seq (CutField.cut rev tmp out .stop) <|
  .seq (CutField.cut rev tmp budget .nil) <| .seq (pushProg out .stop) <|
  .seq (pops 6) <| .seq clipProg (transferProg rev (fun j => decide (j = out)))

private def inputWord (z : List Sym) (k p : ℕ) := z ++ .nil :: (Code.code k ++ Code.code p)
private def adjusted (w : List Sym) (k : ℕ) := min k ((w.count .nil - 6 + 2)/3)
private def emitWord (z : List Sym) (k p : ℕ) := z ++ (Code.code (adjusted (inputWord z k p) k) ++ Code.code p)

private theorem post_exec (z : List Sym) (k p : ℕ) :
    let w := inputWord z k p
    ∃ t n, postProg.Exec (fun j => if j = inp then w else []) t n ∧
      t out = emitWord z k p ∧ n ≤ 65*(w.length+1) := by
  let w := inputWord z k p
  let N := w.count .nil
  let a := adjusted w k
  let kp := List.replicate k Sym.one ++ .nil :: z.reverse
  let pp := List.replicate p Sym.one ++ .stop :: kp
  have revw : w.reverse = .stop :: pp := by
    simp [w,inputWord,kp,pp,Code.code,List.append_assoc]
  have start := copyCount_exec w [] 0 [] []
  simp only [List.append_nil,Nat.add_zero,revw] at start
  let t₁ := st [] pp N [] []
  let t₂ := st [] kp N [] (Code.code p)
  let t₃ := st [] z.reverse N (unary k) (Code.code p)
  let t₄ := st [] z.reverse N (unary k) (.stop :: Code.code p)
  have pop := (stack_basic_macros rev (st [] (.stop::pp) N [] [])).2.1
  have ep : Function.update (st [] (.stop::pp) N [] []) rev pp = t₁ := by funext j; cases j <;> rfl
  change (popProg rev).Exec _ (Function.update _ rev pp) 1 at pop
  rw [ep] at pop
  have cp := CutField.cut_at rev tmp out (by decide) (by decide) (by decide) t₁ .stop
    (List.replicate p Sym.one) (by simp) kp rfl rfl
  have ec : Function.update (Function.update t₁ rev kp) out
      (List.replicate p Sym.one ++ .stop :: t₁ out) = t₂ := by funext j; cases j <;> rfl
  rw [ec] at cp
  have ck := CutField.cut_at rev tmp budget (by decide) (by decide) (by decide) t₂ .nil
    (List.replicate k Sym.one) (by simp) z.reverse rfl rfl
  have ek : Function.update (Function.update t₂ rev z.reverse) budget
      (List.replicate k Sym.one ++ .nil :: t₂ budget) = t₃ := by funext j; cases j <;> rfl
  rw [ek] at ck
  have push := (stack_basic_macros out t₃).1 Sym.stop
  have eu : Function.update t₃ out (.stop :: t₃ out) = t₄ := by funext j; cases j <;> rfl
  rw [eu] at push
  have drop := pops_exec 6 N [] z.reverse (unary k) (.stop :: Code.code p)
  obtain ⟨n',b,j,hj,clip⟩ := clip_exec k (N-6) [] z.reverse (.stop :: Code.code p)
  let endStore := st [] z.reverse n' b (List.replicate a .one ++ .stop :: Code.code p)
  have tr := stack_transfer rev (fun i => decide (i = out)) endStore
  have run := StackProg.Exec.seq start (.seq pop (.seq cp (.seq ck (.seq push (.seq drop (.seq clip tr))))))
  have initial : (fun j : R => if j = inp then w else []) = st w [] 0 [] [] := by funext j; cases j <;> rfl
  change ∃ t n, postProg.Exec (fun j => if j = inp then w else []) t n ∧ _
  rw [initial]
  refine ⟨_,_,run,?_,?_⟩
  · change transferStore rev _ endStore out = emitWord z k p
    simp [endStore,transferStore,st,emitWord,Code.code,a,w,List.append_assoc]
  · have hl : w.length = z.length + (1+(k+1)+(p+1)) := by
      simp [w,inputWord,Code.code] <;> omega
    have hr : (endStore rev).length = z.length := by simp [endStore,st]
    simp only [List.length_replicate,hr]
    dsimp only [w] at *
    omega

private def profilePrefix (C : List ℕ) (R U : List (List ℕ)) :=
  Code.code C ++ (Code.code R ++ U.flatMap (fun x => Sym.cons :: Code.code x))

private def emit (x : GraphAddElection) :=
  let (C,R,U,k,p) := x
  emitWord (profilePrefix C R U) k p

theorem post_polytime :
    ∃ f : List Sym → List Sym, PolyTimeComputable f ∧ (∀ x : GraphAddElection, f (Code.code x) = emit x) ∧ f [] = [] := by
  obtain ⟨f,hp,hy,hn⟩ := StackGuard.compile_codes inp out (by decide) postProg emit 65 1 (by
    rintro ⟨C,R,U,k,p⟩
    have hw : Code.code (C,R,U,k,p) = inputWord (profilePrefix C R U) k p := by
      change Code.code C ++ (Code.code R ++ ((U.flatMap (fun x => Sym.cons :: Code.code x) ++ [Sym.nil]) ++ _)) = _
      simp [inputWord,profilePrefix,List.append_assoc] <;> rfl
    rw [hw,pow_one]
    exact post_exec _ _ _)
  refine ⟨f,hp,hy,hn [] ?_⟩
  rintro ⟨⟨C,R,U,k,p⟩,h⟩
  have hh := congrArg List.length h
  simp [Code.code] at hh

private theorem nat_count (n : ℕ) : (Code.code n).count .nil = 0 := by
  change (List.replicate n Sym.one ++ [Sym.stop]).count .nil = 0
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ,List.count_cons] using ih

private theorem list_count {T : Type} [Code T] (xs : List T) (k : ℕ)
    (h : ∀ x : T, (Code.code x).count .nil = k) :
    (Code.code xs).count .nil = k*xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have enc : Code.code (x::xs) = Sym.cons :: Code.code x ++ Code.code xs := by
      change ((x::xs).flatMap (fun a => Sym.cons :: Code.code a) ++ [Sym.nil]) = _
      simp [Code.code,List.append_assoc]
    rw [enc]
    simp [List.count_cons,h,ih,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem emit_empty (C : List ℕ) (R : List (List ℕ)) (k p : ℕ) (hm : R.length % 3 = 0) :
    emit (C,R,[],k,p) = Code.code (asDeletion (C,R,[],k,p)) := by
  have c (xs : List ℕ) : (Code.code xs).count .nil = 1 := by simpa using list_count xs 0 nat_count
  have r : (Code.code R).count .nil = R.length+1 := by simpa using list_count R 1 c
  let z := profilePrefix C R []
  have count : (inputWord z k p).count .nil = R.length+3 := by
    simp [z,inputWord,profilePrefix,List.count_cons,c,r,nat_count,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  have eq : adjusted (inputWord z k p) k = min k (R.length/3-1) := by
    unfold adjusted
    rw [count]
    congr 1
    omega
  change z ++ (Code.code (adjusted (inputWord z k p) k) ++ Code.code p) = _
  rw [eq]
  change _ = Code.code C ++ (Code.code R ++ (Code.code (min k (R.length/3-1)) ++ Code.code p))
  simp [z,profilePrefix,List.append_assoc]

theorem election_post :
    ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
      (∀ x : GraphDelInput, f (Code.code (graphAddElection (asAddition x))) = Code.code (graphDelElection x)) ∧
      f [] = [] := by
  obtain ⟨f,hp,hy,hn⟩ := post_polytime
  refine ⟨f,hp,?_,hn⟩
  intro x
  rw [hy,← addition_to_deletion x]
  have shape := addition_shape x
  generalize graphAddElection (asAddition x) = y at shape ⊢
  obtain ⟨c,r,u,k,p⟩ := y
  obtain ⟨hu,hm⟩ := shape
  change u = [] at hu
  subst u
  exact emit_empty c r k p hm

end VHC.YoungControl.DelBridge.Post


open VHC VHC.YoungControl CookPvsNP

theorem solution : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
    (∀ x : GraphDelInput, f (Code.code x) = Code.code (graphDelElection x)) ∧
    ∀ w, (¬ ∃ x : GraphDelInput, w = Code.code x) → f w = [] := by
  obtain ⟨pre,hpre,epre,zpre⟩ := DelBridge.asAddition_polytime
  obtain ⟨add,hadd,eadd,zadd⟩ := add_election_encoding_polytime
  obtain ⟨post,hpost,epost,zpost⟩ := DelBridge.Post.election_post
  have hn : add [] = [] := zadd [] (by
    rintro ⟨⟨V,U,E,k,p⟩,h⟩
    have := congrArg List.length h
    simp [Code.code] at this)
  refine ⟨post ∘ (add ∘ pre),polyTimeComputable_comp _ _ (polyTimeComputable_comp _ _ hpre hadd) hpost,?_,?_⟩
  · intro x
    simp only [Function.comp_apply,epre,eadd,epost]
  · intro w hw
    simp only [Function.comp_apply,zpre w hw,hn,zpost]
