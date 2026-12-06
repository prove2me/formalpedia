-- Prove2me | solution 1 for ssc_tm_stack_program
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:27.040097+00:00
-- url     : https://prove2.me/submissions/729c59ad-915f-4029-8a5a-4e24603e2756

import Definitions.hex_8b.hex_20.Def_SscStackAccess

namespace Ssc.StackCode.Physical

variable {k : ℕ} {Q : Type} (P : Program k Q) (N : Numbering k Q)

private theorem keep (s r : Label k Q) (L R : List Symbol) (p : ℤ)
    (h : transition P s (read R)=some (r,.write (read R))) :
    advance (machine P N) (cfg N s L R p)=some (cfg N r L R p) := by
  have h' : transition P s (Turing.Tape.mk₂ L R).head = some (r,.write (Turing.Tape.mk₂ L R).head) := by
    rwa [head]
  simp [advance,Turing.TM0.step,displacement,cfg,label P N h',Turing.Tape.write_self]

private def select (e z o : Q) : List Bool → Q
  | [] => e
  | false::_ => z
  | true::_ => o

private def row (op : Op Q) (w : List Bool) : Q × List Bool :=
  match op with
  | .push b q => (q,b::w)
  | .peek e z o => (select e z o w,w)
  | .pop e z o => (select e z o w,w.tail)

private theorem oneRow (op : Op Q) (w : List Bool) (L R : List Symbol) (cap : ℕ)
    (lc : Symbol.blank∉L) (rc : Symbol.blank∉R) (bound : L.length+w.length+1+R.length≤cap) :
    ∃ t ≤ 5*(L.length+w.length+1+R.length+1),
      Segment (machine P N) (-1) cap (cfg N (.seek 0 op) L (w.map bit ++ .sep::R) L.length) t
        (cfg N (.run (row op w).1) [] (L.reverse++(row op w).2.map bit++ .sep::R) 0) := by
  let suffix := w.map bit++(.sep::R)
  have sl : suffix.length=w.length+1+R.length := by simp [suffix]; omega
  have bnd : (-1:ℤ)≤L.length ∧ (L.length:ℤ)≤cap := by omega
  have clear : Symbol.blank∉suffix := by simp [suffix,bitsClean,rc]
  have simple (q : Q)
      (h : transition P (.seek 0 op) (read suffix)=some (.stepBack q,.write (read suffix))) :
      Segment (machine P N) (-1) cap (cfg N (.seek 0 op) L suffix L.length) (L.length+3)
        (cfg N (.run q) [] (L.reverse++suffix) 0) := by
    exact Segment.cons bnd (keep P N _ _ _ _ _ h) (returnAt P N q cap L suffix lc (by omega))
  cases op with
  | push b q =>
    have a := keep P N (.seek 0 (.push b q)) (.carry (bit b) q) L suffix L.length (by rfl)
    have active : bit b ≠ .blank := by cases b <;> decide
    have path := Segment.cons bnd a (pushAt P N q cap (bit b) L suffix active lc clear (by omega))
    refine ⟨_,?_,by simpa [row,suffix,List.append_assoc] using path⟩
    simp [suffix] at sl ⊢
    omega
  | peek e z o =>
    have h : transition P (.seek 0 (.peek e z o)) (read suffix)=some
        (.stepBack (select e z o w),.write (read suffix)) := by
      cases w with
      | nil => rfl
      | cons b v => cases b <;> rfl
    refine ⟨L.length+3,?_,by simpa [row,suffix,List.append_assoc] using simple (select e z o w) h⟩
    omega
  | pop e z o =>
    cases w with
    | nil =>
      have path := simple e (by rfl)
      exact ⟨L.length+3,by simp; omega,by simpa [row,select,suffix] using path⟩
    | cons b w =>
      let q := if b then o else z
      have go := right P N (.seek 0 (.pop e z o)) (.readNext q) (bit b) L (w.map bit ++ .sep::R) L.length
        (by cases b <;> rfl)
      have hlen : (w.map bit ++ .sep::R).length=w.length+1+R.length := by simp; omega
      have rest := popLoop P N q cap (bit b) L (w.map bit ++ .sep::R) lc
        (by simp [bitsClean,rc]) (by simp at bound ⊢; omega)
      have hq : q = select e z o (b::w) := by cases b <;> rfl
      have path := Segment.cons bnd go rest
      refine ⟨_,?_,by simpa [hq,row,List.append_assoc] using path⟩
      simp at bound ⊢
      omega

private theorem rowsUpdate (s : Banks k) (i : Fin k) (v : List Bool) :
    List.ofFn (Function.update s i v) = (List.ofFn s).set i.val v := by
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    have hj : j<k := by simpa using h₁
    by_cases eq : j = i.val
    · subst j
      simp
    · have ne : (⟨j,hj⟩ : Fin k) ≠ i := fun e => eq (congrArg Fin.val e)
      simp [List.getElem_set,eq,Ne.symm eq,ne]

private theorem packParts (a b : List (List Bool)) (w : List Bool) :
    packRows (a++w::b)=packRows a++w.map bit++ .sep::packRows b := by
  simp [packRows,List.append_assoc]

private theorem accessStep (s : Banks k) (i : Fin k) (op : Op Q) (cap : ℕ)
    (bound : (pack s).length≤cap) :
    ∃ t ≤ 7*((pack s).length+1), Segment (machine P N) (-1) cap
      (cfg N (.seek i.castSucc op) [] (pack s) 0) t
      (cfg N (.run (act i op s).1) [] (pack (act i op s).2) 0) := by
  let rows := List.ofFn s
  let a := rows.take i.val
  let b := rows.drop (i.val+1)
  have valid : i.val<rows.length := by simpa [rows] using i.isLt
  have split : rows=a++s i::b := by
    have eq := List.take_append_drop i.val rows
    rw [List.drop_eq_getElem_cons valid] at eq
    simpa [a,b,rows] using eq.symm
  have sizeA : a.length=i.val := by simp [a,rows,Nat.min_eq_left i.isLt.le]
  have packed : pack s=packRows a++(s i).map bit++ .sep::packRows b :=
    (congrArg packRows split).trans (packParts a b (s i))
  have size : (pack s).length=(packRows a).length+(s i).length+1+(packRows b).length := by
    rw [packed]
    simp
    omega
  have repl (v : List Bool) : pack (Function.update s i v)=packRows a++v.map bit++ .sep::packRows b := by
    unfold pack
    rw [rowsUpdate, List.set_eq_take_append_cons_drop, if_pos valid]
    exact packParts a b v
  have tailEq : pack (act i op s).2=packRows a++(row op (s i)).2.map bit++ .sep::packRows b := by
    cases op with
    | push v q => exact repl (v::s i)
    | pop e z o => exact repl (s i).tail
    | peek e z o => exact packed
  have pc : (act i op s).1=(row op (s i)).1 := by
    cases op with
    | push v q => rfl
    | peek e z o => cases h : s i with | nil => simp [act,row,h,select] | cons v xs => cases v <;> simp [act,row,h,select]
    | pop e z o => cases h : s i with | nil => simp [act,row,h,select] | cons v xs => cases v <;> simp [act,row,h,select]
  have pref := skipRows P N i.castSucc op a [] ((s i).map bit++ .sep::packRows b) cap
    (by simp [sizeA]) (by simp; omega)
  have clean : Symbol.blank∉(packRows a).reverse := by simpa using rowsClean a
  obtain ⟨u,hut,rest⟩ := oneRow P N op (s i) (packRows a).reverse (packRows b) cap clean (rowsClean b) (by simp; omega)
  simp only [List.length_reverse,List.reverse_reverse] at rest hut
  have path := join (by simpa only [List.append_nil,List.length_nil,Nat.cast_zero,zero_add] using pref) rest
  refine ⟨_,?_,by simpa [packed,tailEq,pc,List.append_assoc] using path⟩
  omega

theorem sourceStep {a b : Q × Banks k} {cap : ℕ} (bounded : (pack a.2).length≤cap) (h : exec P a=some b) :
    ∃ t ≤ 8*((pack a.2).length+1), Segment (machine P N) (-1) cap (cfg N (.run a.1) [] (pack a.2) 0)
      t (cfg N (.run b.1) [] (pack b.2) 0) := by
  obtain ⟨q,s⟩ := a
  have bz : (-1:ℤ)≤0 ∧ (0:ℤ)≤cap := by omega
  cases hp : P q with
  | halt => simp [exec,hp] at h
  | jump q' =>
    have hb : (q',s)=b := by simpa [exec,hp] using h
    subst b
    have step := keep P N (.run q) (.run q') [] (pack s) 0 (by simp [transition,hp])
    exact ⟨1,by omega,Segment.cons bz step (Segment.stop _ bz)⟩
  | access i op =>
    have hb : act i op s=b := by simpa [exec,hp] using h
    subst b
    obtain ⟨t,ht,tail⟩ := accessStep P N s i op cap bounded
    have step := keep P N (.run q) (.seek i.castSucc op) [] (pack s) 0 (by simp [transition,hp])
    exact ⟨_,by simp only; omega,Segment.cons bz step tail⟩

end Ssc.StackCode.Physical

open Ssc Ssc.StackCode

theorem solution {k B T : ℕ} {Q : Type} (P : Program k Q) (N : Numbering k Q)
    {a b : Q × Banks k} (run : Run P B a T b) :
    ∃ t ≤ 8*(B+1)*T, Segment (machine P N) (-1) B (cfg N (.run a.1) [] (pack a.2) 0)
      t (cfg N (.run b.1) [] (pack b.2) 0) := by
  induction run with
  | stop c _ =>
    exact ⟨0,by simp,Segment.stop _ (show (-1:ℤ)≤0 ∧ (0:ℤ)≤B by omega)⟩
  | @next a d e n bounded step _ ih =>
    obtain ⟨v,ht,first⟩ := Physical.sourceStep P N bounded step
    obtain ⟨w,hu,tail⟩ := ih
    refine ⟨_,?_,Physical.join first tail⟩
    rw [Nat.mul_succ]
    omega
