-- Prove2me | solution 1 for ssc_tm_spread_input
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:30.257357+00:00
-- url     : https://prove2.me/submissions/8d3f7178-574a-4620-8fe8-ba947c0dbc5a

import Definitions.hex_5a.hex_d0.Def_SscSpreadTape
import Mathlib.Tactic.Ring
namespace SpreadProof
open Ssc

private def back (s : Fin 10) (x y : Symbol) (L R : List Symbol) (p : ℤ) : Cfg 159 × ℤ :=
  (⟨spreadLabel s x y,(Turing.Tape.mk₂ L R).move .left⟩,p)

private theorem leftTape (L R : List Symbol) (x : Symbol) :
    (Turing.Tape.mk₂ (x::L) R).move .left=Turing.Tape.mk₂ L (x::R) := by
  simp [Turing.Tape.mk₂,Turing.Tape.move_left_mk',Turing.ListBlank.tail_mk,Turing.ListBlank.head_mk,Turing.ListBlank.cons_mk]
private theorem backCons (s : Fin 10) (x y v : Symbol) (L R : List Symbol) (p : ℤ) :
    back s x y (v::L) R p=spreadCfg s x y L (v::R) p := by simp [back,spreadCfg,leftTape]

private theorem join {lo hi : ℤ} {x y z : Cfg 159 × ℤ} {t u : ℕ}
    (a : Segment spreadMachine lo hi x t y) (b : Segment spreadMachine lo hi y u z) :
    Segment spreadMachine lo hi x (t+u) z := by
  induction a with
  | stop => simpa using b
  | cons bounds step _ ih => simpa [Nat.succ_add] using Segment.cons bounds step (ih b)

private theorem one {lo hi : ℤ} {x y : Cfg 159 × ℤ} (act : advance spreadMachine x=some y)
    (a : lo≤x.2 ∧ x.2≤hi) (b : lo≤y.2 ∧ y.2≤hi) : Segment spreadMachine lo hi x 1 y := .cons a act (.stop _ b)

private theorem label {s t : Fin 10} {a b c d x : Symbol} {ins : Turing.TM0.Stmt Symbol}
    (h : spreadAction (s,symbolIndex a,symbolIndex b) x=some ((t,symbolIndex c,symbolIndex d),ins)) :
    spreadMachine (spreadLabel s a b) x=some (spreadLabel t c d,ins) := by simp [spreadMachine,spreadLabel,h]

private theorem right (s t : Fin 10) (a b c d x : Symbol) (L R : List Symbol) (p : ℤ)
    (h : spreadAction (s,symbolIndex a,symbolIndex b) x=some ((t,symbolIndex c,symbolIndex d),.move .right)) :
    advance spreadMachine (spreadCfg s a b L (x::R) p)=some (spreadCfg t c d (x::L) R (p+1)) := by
  simp [advance,Turing.TM0.step,displacement,spreadCfg,show (Turing.Tape.mk₂ L (x::R)).head=x by rfl,label h]
  rfl

private theorem left (s t : Fin 10) (a b c d x : Symbol) (L R : List Symbol) (p : ℤ)
    (h : spreadAction (s,symbolIndex a,symbolIndex b) x=some ((t,symbolIndex c,symbolIndex d),.move .left)) :
    advance spreadMachine (spreadCfg s a b L (x::R) p)=some (back t c d L (x::R) (p-1)) := by
  simp [advance,Turing.TM0.step,displacement,spreadCfg,back,show (Turing.Tape.mk₂ L (x::R)).head=x by rfl,label h,Int.sub_eq_add_neg]

private theorem write (s t : Fin 10) (a b c d x y : Symbol) (L R : List Symbol) (p : ℤ)
    (h : spreadAction (s,symbolIndex a,symbolIndex b) x=some ((t,symbolIndex c,symbolIndex d),.write y)) :
    advance spreadMachine (spreadCfg s a b L (x::R) p)=some (spreadCfg t c d L (y::R) p) := by
  simp [advance,Turing.TM0.step,displacement,spreadCfg,show (Turing.Tape.mk₂ L (x::R)).head=x by rfl,label h]
  rfl

private theorem roundTrip (xs : List Symbol) (a b : Symbol) (L R : List Symbol) (p lo hi : ℤ)
    (clean : Symbol.blank∉xs) (held : b≠.blank) (low : lo≤p-xs.length) (high : p+1≤hi) :
    Segment spreadMachine lo hi (back 2 a b (xs++.blank::L) R p) (3*xs.length+2)
      (spreadCfg 5 a .blank (b::xs++L) R (p+1)) := by
  induction xs generalizing b R p with
  | nil =>
    have w := write 2 4 a b a .blank .blank b L R p (by cases b <;> rfl)
    have mv := right 4 5 a .blank a .blank b L R p rfl
    have bnd : lo≤p ∧ p≤hi := by simp at low; omega
    have path := Segment.cons bnd w (Segment.cons bnd mv (Segment.stop _ (show lo≤p+1 ∧ p+1≤hi by omega)))
    simpa [backCons] using path
  | cons x xs ih =>
    have hx : x≠.blank := fun eq=>clean (eq ▸ List.mem_cons_self)
    have hc : Symbol.blank∉xs := fun h=>clean (List.mem_cons_of_mem _ h)
    have bnd : lo≤p ∧ p≤hi := by simp at low; omega
    let Z := xs++.blank::L
    have w := write 2 3 a b a x x b Z R p (by cases b <;> simp [spreadAction,hx,indexSymbol,symbolIndex])
    have mv := left 3 2 a x a x b Z R p rfl
    have there := ih x (b::R) (p-1) hc hx (by simp at low; omega) (by omega)
    rw [show p-1+1=p by omega] at there
    have ret := right 5 5 a .blank a .blank b (x::xs++L) R p (by simp [spreadAction,held,symbolIndex])
    have last := one ret bnd (show lo≤p+1 ∧ p+1≤hi by omega)
    have full := Segment.cons bnd w (Segment.cons bnd mv (join there last))
    convert full using 1 <;> simp [Z,backCons] <;> omega

private theorem round (x : Symbol) (pref L R : List Symbol) (p lo hi : ℤ)
    (hx : x≠.blank) (clean : Symbol.blank∉pref) (low : lo≤p-1-pref.length) (high : p+1≤hi) :
    Segment spreadMachine lo hi (spreadCfg 0 .blank .blank (pref++.blank::L) (x::R) p)
      (3*pref.length+6) (spreadCfg 0 .blank .blank (x::x::pref++L) R (p+1)) := by
  have bounds : lo≤p ∧ p≤hi := by omega
  have w := write 0 1 .blank .blank x x x .blank (pref++.blank::L) R p (by simp [spreadAction,hx,symbolIndex])
  have mv := left 1 2 x x x x .blank (pref++.blank::L) R p rfl
  have there := roundTrip pref x x L (.blank::R) (p-1) lo hi clean hx low (by omega)
  rw [show p-1+1=p by omega] at there
  have restore := write 5 6 x .blank .blank .blank .blank x (x::pref++L) R p (by cases x <;> rfl)
  have next := right 6 0 .blank .blank .blank .blank x (x::pref++L) R p rfl
  have last := Segment.cons bounds restore (Segment.cons bounds next (Segment.stop _ (show lo≤p+1 ∧ p+1≤hi by omega)))
  have total := Segment.cons bounds w (Segment.cons bounds mv (join there last))
  convert total using 1 <;> rfl

end SpreadProof
namespace SpreadLoop
open Ssc SpreadProof

private theorem pad (xs : List Symbol) : Turing.ListBlank.mk xs=Turing.ListBlank.mk (xs++[.blank]) := by
  apply Quotient.sound'
  exact Or.inl ⟨1,rfl⟩

private theorem addL (q : Fin 10) (a b : Symbol) (xs R : List Symbol) (p : ℤ) :
    spreadCfg q a b (xs++[.blank]) R p=spreadCfg q a b xs R p := by
  unfold spreadCfg Turing.Tape.mk₂
  rw [←pad xs]

private theorem twice (xs : List Symbol) : (filledTrack xs).length=2*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [filledTrack] at ih ⊢; omega

private theorem clean (xs : List Symbol) (valid : Symbol.blank∉xs) : Symbol.blank∉(filledTrack xs).reverse := by
  simp only [List.mem_reverse,filledTrack,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
  rintro ⟨x,hx,h|h⟩ <;> exact valid (h.symm ▸ hx)

private theorem loop (n : ℕ) (rest front : List Symbol) (hsize : front.length+rest.length=n)
    (remaining : Symbol.blank∉rest) (done : Symbol.blank∉front) :
    Segment spreadMachine (-(n:ℤ)-1) (n+1)
      (spreadCfg 0 .blank .blank (filledTrack front).reverse rest front.length)
      (6*front.length*rest.length+3*rest.length*(rest.length+1))
      (spreadCfg 0 .blank .blank (filledTrack (front++rest)).reverse [] n) := by
  induction rest generalizing front with
  | nil =>
    have len : front.length=n := by simpa using hsize
    simpa [len] using (Segment.stop (M:=spreadMachine) (spreadCfg 0 .blank .blank (filledTrack front).reverse [] (n:ℤ))
      (show -(n:ℤ)-1≤n ∧ (n:ℤ)≤n+1 by omega))
  | cons x xs ih =>
    let F := front++[x]
    have hx : x≠.blank := fun eq=>remaining (eq ▸ List.mem_cons_self)
    have active : Symbol.blank∉xs := fun h=>remaining (List.mem_cons_of_mem _ h)
    have cleanF : Symbol.blank∉F := by simp [F,done,hx.symm]
    have sizeF : F.length+xs.length=n := by simp [F] at *; omega
    have lenF : F.length=front.length+1 := by simp [F]
    have revF : (filledTrack F).reverse=x::x::(filledTrack front).reverse := by simp [F,filledTrack,List.reverse_append]
    have ids : F++xs=front++x::xs := by simp [F]
    have lengthPref : (filledTrack front).reverse.length=2*front.length := by simp [twice]
    have part := SpreadProof.round x (filledTrack front).reverse [] xs (front.length:ℤ) (-(n:ℤ)-1) (n+1) hx (clean front done)
      (by rw [lengthPref]; simp; omega) (by omega)
    simp only [List.append_nil,addL,lengthPref] at part
    have tail := ih F sizeF active cleanF
    rw [revF,ids,lenF] at tail
    push_cast at tail
    have all := SpreadProof.join part tail
    have count : 3*(2*front.length)+6+(6*(front.length+1)*xs.length+3*xs.length*(xs.length+1))=
        6*front.length*(x::xs).length+3*(x::xs).length*((x::xs).length+1) := by simp only [List.length_cons]; ring
    rw [count] at all
    exact all

private theorem returnScan (xs L R : List Symbol) (p lo hi : ℤ) (valid : Symbol.blank∉xs)
    (low : lo≤p-xs.length) (high : p≤hi) :
    Segment spreadMachine lo hi (SpreadProof.back 7 .blank .blank (xs++L) R p) xs.length
      (SpreadProof.back 7 .blank .blank L (xs.reverse++R) (p-xs.length)) := by
  induction xs generalizing R p with
  | nil => simpa using (Segment.stop (M:=spreadMachine) (SpreadProof.back 7 .blank .blank L R p) (show lo≤p ∧ p≤hi by simp at low; omega))
  | cons x xs ih =>
    have hx : x≠.blank := fun eq=>valid (eq ▸ List.mem_cons_self)
    have step := SpreadProof.left 7 7 .blank .blank .blank .blank x (xs++L) R p (by simp [spreadAction,hx,symbolIndex])
    have tail := ih (x::R) (p-1) (fun h=>valid (List.mem_cons_of_mem x h)) (by simp at low; omega) (by omega)
    have run := Segment.cons (show lo≤p ∧ p≤hi by simp at low; omega) step tail
    have pos : p-1-(xs.length:ℤ)=p-(x::xs).length := by simp; omega
    simpa [List.reverse_cons,List.append_assoc,SpreadProof.backCons,pos] using run

private theorem terminal (xs : List Symbol) (p lo hi : ℤ) (valid : Symbol.blank∉xs)
    (low : lo≤p-xs.length-1) (high : p≤hi) (next : p-xs.length+1≤hi) :
    let final : Cfg 159 × ℤ := (⟨spreadLabel 9 .blank .blank,(Turing.Tape.mk₂ [] xs.reverse).move .right⟩,p-xs.length+1)
    Segment spreadMachine lo hi (spreadCfg 0 .blank .blank xs [] p) (xs.length+3) final := by
  let base : ℤ := p-xs.length
  have act := SpreadProof.left 0 7 .blank .blank .blank .blank .blank (xs++[.blank]) [] p rfl
  have scan := returnScan xs [.blank] [.blank] (p-1) lo hi valid (by omega) (by omega)
  rw [show p-1-(xs.length:ℤ)=base-1 by dsimp [base]; omega,SpreadProof.backCons] at scan
  have right := SpreadProof.right 7 8 .blank .blank .blank .blank .blank [] (xs.reverse++[.blank]) (base-1) rfl
  rw [show base-1+1=base by omega] at right
  have move : advance spreadMachine (spreadCfg 8 .blank .blank [.blank] (xs.reverse++[.blank]) base)=
      some ((⟨spreadLabel 9 .blank .blank,(Turing.Tape.mk₂ [.blank] (xs.reverse++[.blank])).move .right⟩ : Cfg 159),base+1) := by
    have h (x : Symbol) : spreadMachine (spreadLabel 8 .blank .blank) x=some (spreadLabel 9 .blank .blank,.move .right) :=
      SpreadProof.label (s:=8) (t:=9) (a:=.blank) (b:=.blank) (c:=.blank) (d:=.blank) rfl
    simp [advance,displacement,spreadCfg,Turing.TM0.step,h]
  have b0 : lo≤base-1 ∧ base-1≤hi := by dsimp [base]; omega
  have b1 : lo≤base ∧ base≤hi := by dsimp [base]; omega
  have final := Segment.cons b0 right (Segment.cons b1 move (Segment.stop _ (show lo≤base+1 ∧ base+1≤hi by dsimp [base]; omega)))
  have all := Segment.cons (show lo≤p ∧ p≤hi by omega) act (SpreadProof.join scan final)
  have init : spreadCfg 0 .blank .blank (xs++[.blank]) [.blank] p=spreadCfg 0 .blank .blank xs [] p := by
    rw [addL]
    unfold spreadCfg Turing.Tape.mk₂
    rw [show ([Symbol.blank]:List Symbol)=[]++[Symbol.blank] by rfl,←pad []]
  have tf : Turing.Tape.mk₂ [.blank] (xs.reverse++[.blank])=Turing.Tape.mk₂ [] xs.reverse := by
    unfold Turing.Tape.mk₂
    rw [←pad xs.reverse,show ([Symbol.blank]:List Symbol)=[]++[Symbol.blank] by rfl,←pad []]
  rw [init,tf] at all
  simpa [base,Nat.add_assoc] using all
end SpreadLoop

open Ssc SpreadLoop

theorem solution (word : List Ssc.Symbol) (valid : Ssc.Symbol.blank∉word) :
    let n := word.length
    let endCfg : Ssc.Cfg 159 × ℤ := (⟨Ssc.spreadLabel 9 .blank .blank,Ssc.filledTape word⟩,1-(n:ℤ))
    Ssc.Segment Ssc.spreadMachine (-(n:ℤ)-1) (n+1) ((Turing.TM0.init word : Ssc.Cfg 159),0)
      (3*n*(n+1)+2*n+3) endCfg ∧ Turing.TM0.step Ssc.spreadMachine endCfg.1=none := by
  let n := word.length
  have fill := loop n word [] (by simp [n]) valid (by simp)
  simp only [filledTrack,List.flatMap_nil,List.reverse_nil,List.length_nil,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,List.nil_append,Int.natCast_zero] at fill
  have len : (filledTrack word).reverse.length=2*n := by simp [twice,n]
  have finish := terminal (filledTrack word).reverse (n:ℤ) (-(n:ℤ)-1) (n+1) (clean word valid)
    (by rw [len]; push_cast; omega) (by omega) (by rw [len]; push_cast; omega)
  dsimp only at finish
  rw [len,List.reverse_reverse] at finish
  have endPos : (n:ℤ)-(2*n:ℕ)+1=1-n := by push_cast; omega
  rw [endPos] at finish
  have all := SpreadProof.join fill finish
  refine ⟨?_,?_⟩
  · have initial : spreadCfg 0 .blank .blank [] word 0=((Turing.TM0.init word : Cfg 159),0) := by
      change ((⟨spreadLabel 0 .blank .blank,Turing.Tape.mk₂ [] word⟩ : Cfg 159),(0:ℤ))=_
      rw [show spreadLabel 0 .blank .blank=0 by decide]
      rfl
    rw [initial] at all
    simpa [n,filledTape,Nat.add_assoc] using all
  · have halt (x : Symbol) : spreadMachine (spreadLabel 9 .blank .blank) x=none := by simp [spreadMachine,spreadLabel,spreadAction]
    simp [Turing.TM0.step,halt]
