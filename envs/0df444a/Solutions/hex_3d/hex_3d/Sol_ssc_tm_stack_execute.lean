-- Prove2me | solution 1 for ssc_tm_stack_execute
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:21.599794+00:00
-- url     : https://prove2.me/submissions/907a2ad9-1802-4f7f-95fb-3231970ad9d3

import Definitions.hex_fb.hex_74.Def_SscStackIO
import Theorems.hex_30.hex_8c.Thm_ssc_tm_stack_program
import Theorems.hex_2d.hex_48.Thm_ssc_tm_spread_input
import Theorems.hex_c1.hex_15.Thm_ssc_tm_sequence
import Theorems.hex_e2.hex_7a.Thm_ssc_tm_segment

namespace Ssc.StackCode.Physical

variable {k : ℕ} {Q : Type} (P : Program (k+1) Q) (N : Numbering (k+1) Q)

private theorem scanInput (q : Q) (w L : List Symbol) (cap : ℕ) (good : Symbol.blank ∉ w)
    (bounded : L.length+2*w.length≤cap) :
    Segment (machine P N) (-1) cap (cfg N (.inputPick q) L (filledTrack w) L.length)
      (4*w.length) (cfg N (.inputPick q) ((binaryTape w).reverse++L) [] ((L.length:ℤ)+2*w.length)) := by
  induction w generalizing L with
  | nil =>
    simpa [binaryTape,filledTrack] using Segment.stop (M:=machine P N) (cfg N (.inputPick q) L [] L.length)
      (show (-1:ℤ)≤L.length ∧ (L.length:ℤ)≤cap by simp at bounded; omega)
  | cons x xs ih =>
    have hx : x≠.blank := fun e => good (e ▸ List.mem_cons_self)
    have hc : Symbol.blank∉xs := fun h => good (List.mem_cons_of_mem _ h)
    have bnd : (-1:ℤ)≤L.length ∧ (L.length:ℤ)≤cap := by simp at bounded; omega
    have bnd' : (-1:ℤ)≤(L.length:ℤ)+1 ∧ (L.length:ℤ)+1≤cap := by simp at bounded; omega
    let a := bit (symbolPair x).1
    let b := bit (symbolPair x).2
    let xs' := filledTrack xs
    have t1 := write P N (.inputPick q) (.inputRight (symbolPair x).2 q) a L (x::x::xs') L.length
      (by simp [transition,read,hx,a])
    have t2 := right P N (.inputRight (symbolPair x).2 q) (.inputWrite (symbolPair x).2 q) a L (x::xs') L.length rfl
    have t3 := write P N (.inputWrite (symbolPair x).2 q) (.inputNext q) b (a::L) (x::xs') (L.length+1) rfl
    have t4 := right P N (.inputNext q) (.inputPick q) b (a::L) xs' (L.length+1) rfl
    have rest := ih (b::a::L) hc (by simp at bounded ⊢; omega)
    have path := Segment.cons bnd t1 (Segment.cons bnd t2 (Segment.cons bnd' t3 (Segment.cons bnd' t4
      (by simpa only [List.length_cons,Nat.cast_succ] using rest))))
    convert path using 1 <;> simp [filledTrack,binary_cons,List.append_assoc,xs',a,b,Int.add_assoc,Int.add_comm,Int.add_left_comm] <;> try omega
    congr 1 <;> omega

private theorem delimiters (q : Q) (m : ℕ) (j : Fin ((k+1)+1)) (L : List Symbol) (cap : ℕ)
    (hj : j.val=m) (clean : Symbol.blank∉L) (bounded : L.length+m≤cap) :
    Segment (machine P N) (-1) cap (cfg N (.sepAfter j q) L [.sep] L.length)
      (L.length+3*m+2) (cfg N (.run q) [] (L.reverse++List.replicate (m+1) .sep) 0) := by
  induction m generalizing j L with
  | zero =>
    have path := backFrom P N q cap L [.sep] (.sepAfter j q) clean (by omega)
      (by simp [transition,hj])
    simpa using path
  | succ m ih =>
    let j' : Fin ((k+1)+1) := ⟨j.val-1,by omega⟩
    have bnd : (-1:ℤ)≤L.length ∧ (L.length:ℤ)≤cap := by omega
    have bnd' : (-1:ℤ)≤(L.length:ℤ)+1 ∧ (L.length:ℤ)+1≤cap := by omega
    have t1 := right P N (.sepAfter j q) (.sepWrite j' q) .sep L [] L.length
      (by simp [transition,j',hj])
    have t2 := write P N (.sepWrite j' q) (.sepAfter j' q) .sep (.sep::L) [] (L.length+1) rfl
    simp only [List.tail_nil] at t2
    have rest := ih j' (.sep::L) (by simp [j',hj]) (by simp [clean]) (by simp; omega)
    have path := Segment.cons bnd t1 (Segment.cons bnd' t2 (by simpa only [List.length_cons,Nat.cast_succ] using rest))
    convert path using 1 <;> simp [List.replicate_succ,List.append_assoc] <;> omega

private theorem prep (q : Q) (word : List Symbol) (cap : ℕ) (good : Symbol.blank∉word)
    (bounded : 2*word.length+k+1≤cap) :
    Segment (machine P N) (-1) cap (onTape N (.inputEnter q) (filledTape word) 1)
      (6*word.length+3*k+4) (cfg N (.run q) [] (pack (initialBanks k word)) 0) := by
  let w := binaryTape word
  let L := w.reverse
  have len : L.length=2*word.length := by simp [L,w,binary_length]
  have enter := move P N (.inputEnter q) (.inputPick q) (filledTape word) 1 .left rfl
  simp only [filledTape,Turing.Tape.move_right_left] at enter
  have scan := scanInput P N q word [] cap good (by simp; omega)
  simp only [List.length_nil,Nat.cast_zero,List.append_nil,zero_add] at scan
  let j : Fin ((k+1)+1) := ⟨k,by omega⟩
  have wSep := write P N (.inputPick q) (.sepAfter j q) .sep L [] L.length (by simp [transition,read,j])
  have rest := delimiters P N q k j L cap rfl (by simpa [L,w] using binary_clean word) (by omega)
  have bnd : (-1:ℤ)≤L.length ∧ (L.length:ℤ)≤cap := by omega
  have suffix := Segment.cons bnd wSep rest
  have p : (L.length:ℤ)=2*(word.length:ℤ) := by exact_mod_cast len
  rw [p] at suffix
  have body := join scan suffix
  have b1 : (-1:ℤ)≤1 ∧ (1:ℤ)≤cap := by omega
  have path := Segment.cons b1 enter body
  convert path using 1 <;> simp [onTape,cfg,pack_initial,L,w,len,binary_length,filledTape] <;> try omega


private def shift {n : ℕ} (a : ℤ) (z : Cfg n × ℤ) : Cfg n × ℤ := (z.1,z.2+a)

private theorem translate {n : ℕ} (M : Machine n) {lo hi : ℤ} {z w : Cfg n × ℤ} {t : ℕ}
    (δ : ℤ) (seg : Segment M lo hi z t w) :
    Segment M (lo+δ) (hi+δ) (shift δ z) t (shift δ w) := by
  induction seg with
  | stop z h => exact .stop _ (by dsimp [shift]; omega)
  | @cons z y w t bounds step _ ih =>
    apply Segment.cons (by dsimp [shift]; omega) _ ih
    rcases z with ⟨c,p⟩
    cases h : Turing.TM0.step M c with
    | none => simp [advance,h] at step
    | some v =>
      have eq : (v,p+displacement M c)=y := by simpa [advance,h] using step
      subst y
      simp [advance,shift,h,Int.add_assoc,Int.add_left_comm,Int.add_comm]

private theorem widen {n : ℕ} {M : Machine n} {lo hi lo' hi' : ℤ} {z w : Cfg n × ℤ} {t : ℕ}
    (path : Segment M lo hi z t w) (lower : lo'≤lo) (upper : hi≤hi') :
    Segment M lo' hi' z t w := by
  induction path with
  | stop z h => exact .stop _ ⟨lower.trans h.1,h.2.trans upper⟩
  | cons b s _ ih => exact .cons ⟨lower.trans b.1,b.2.trans upper⟩ s ih

private theorem output {n : ℕ} (l : Fin (n+1)) (word : Banks (k+1)) :
    outputAt (q:=n) ⟨l,Turing.Tape.mk₂ [] (pack word)⟩ (word 0) := by
  rw [first_row]
  constructor
  · intro i
    have len : i.val<((word 0).map bit).length := by simpa using i.isLt
    simp only [Turing.Tape.mk₂,Turing.Tape.mk'_nth_nat,Turing.ListBlank.nth_mk,List.getI_eq_getElem?_getD]
    rw [List.getElem?_append_left len]
    simp [bit]
  · simp [Turing.Tape.mk₂,Turing.Tape.mk'_nth_nat,Turing.ListBlank.nth_mk,List.getI_eq_getElem?_getD]

end Ssc.StackCode.Physical

open Ssc Ssc.StackCode Ssc.StackCode.Physical

theorem solution {k B T : ℕ} {Q : Type} [Fintype Q]
    (P : Program (k+1) Q) (entry finish : Q) (word : List Symbol) (out : Banks (k+1))
    (good : Symbol.blank∉word) (halt : P finish=.halt)
    (run : Run P B (entry,initialBanks k word) T (finish,out)) :
    ∃ t ≤ 3*word.length*(word.length+1)+8*word.length+3*k+8+8*(B+1)*T,
      HaltsUsing (compile P entry) word (fun bits => bits=out 0) t (2*word.length+B+3) := by
  let n := word.length
  let N : Numbering (k+1) Q := inputNumbering entry
  have bounded : (pack (initialBanks k word)).length≤B := by cases run <;> assumption
  have cap : 2*word.length+k+1≤B := by simpa [pack_initial,binary_length,Nat.add_assoc] using bounded
  have stage := prep P N entry word B good cap
  obtain ⟨u,hu,body⟩ := ssc_tm_stack_program P N run
  have both := join stage body
  obtain ⟨spread,stop⟩ := ssc_tm_spread_input word good
  let lo : ℤ := -(n:ℤ)-1
  let hi : ℤ := (n:ℤ)+B+1
  have first := widen spread (le_refl lo) (show (word.length:ℤ)+1≤hi by dsimp [hi,n]; omega)
  have second := widen (translate (machine P N) (-(n:ℤ)) both)
    (show lo≤(-1:ℤ)+ -(n:ℤ) by dsimp [lo]; omega)
    (show (B:ℤ)+ -(n:ℤ)≤hi by dsimp [hi]; omega)
  have entryZero : N.states (.inputEnter entry)=0 := numbering_entry _
  have src : (shift (-(n:ℤ)) (onTape N (.inputEnter entry) (filledTape word) 1))=
      ((⟨0,filledTape word⟩ : Cfg N.count),1-(n:ℤ)) := by simp [shift,onTape,entryZero,sub_eq_add_neg]
  rw [src] at second
  obtain ⟨path,finalHalt⟩ := ssc_tm_sequence spreadMachine (machine P N) first stop second
  have h : Turing.TM0.step (machine P N) (⟨N.states (.run finish),Turing.Tape.mk₂ [] (pack out)⟩ : Cfg N.count)=none := by
    simp [Turing.TM0.step,machine,transition,halt]
  have stopped := finalHalt h
  have initial : after (compile P entry) word 0=some
      (liftPos (firstLabel N.count) ((Turing.TM0.init word : Cfg 159),0)) := by
    change some (Turing.TM0.init word,0)=_
    rfl
  obtain ⟨endRun,visits⟩ := ssc_tm_segment word initial path
  let t := (3*n*(n+1)+2*n+3)+1+(6*n+3*k+4+u)
  let z := liftPos (secondLabel 159) (shift (-(n:ℤ)) (cfg N (.run finish) [] (pack out) 0))
  refine ⟨t,?_,z.1,z.2,lo,hi,out 0,?_,stopped,?_,rfl,?_,?_,?_,?_⟩
  · dsimp [t,n]
    omega
  · simpa only [Nat.zero_add] using endRun
  · exact output _ out
  · dsimp [lo]; omega
  · dsimp [hi,n]; omega
  · dsimp [lo,hi,n]; omega
  · intro j hj c p seen
    exact visits j hj (c,p) (by simpa using seen)
