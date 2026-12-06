-- Prove2me | solution 1 for ssc_tm_fill_track
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:16.868039+00:00
-- url     : https://prove2.me/submissions/dd01b165-5b5e-4d38-a199-3be9b6e4c2e6

import Definitions.hex_02.hex_76.Def_SscFillTrack
namespace FillProof
open Ssc
private def back (s : Fin 7) (b : Symbol) (L R : List Symbol) (p : ℤ) : Cfg 27 × ℤ :=
  (⟨fillLabel s b,(Turing.Tape.mk₂ L R).move .left⟩,p)

private theorem tapeLeft (L R : List Symbol) (x : Symbol) :
    (Turing.Tape.mk₂ (x::L) R).move .left=Turing.Tape.mk₂ L (x::R) := by
  simp [Turing.Tape.mk₂,Turing.Tape.move_left_mk',Turing.ListBlank.tail_mk,Turing.ListBlank.head_mk,Turing.ListBlank.cons_mk]

private theorem backCons (s : Fin 7) (b x : Symbol) (L R : List Symbol) (p : ℤ) :
    back s b (x::L) R p=fillCfg s b L (x::R) p := by simp [back,fillCfg,tapeLeft]

private theorem joined {lo hi : ℤ} {x y z : Cfg 27 × ℤ} {t u : ℕ}
    (first : Segment fillMachine lo hi x t y) (second : Segment fillMachine lo hi y u z) :
    Segment fillMachine lo hi x (t+u) z := by
  induction first with
  | stop _ _ => simpa using second
  | cons bounds action _ ih => simpa [Nat.succ_add] using Segment.cons bounds action (ih second)

private theorem oneStep {lo hi : ℤ} {x y : Cfg 27 × ℤ} (h : advance fillMachine x=some y)
    (hx : lo≤x.2 ∧ x.2≤hi) (hy : lo≤y.2 ∧ y.2≤hi) : Segment fillMachine lo hi x 1 y :=
  .cons hx h (.stop y hy)

private theorem label {s t : Fin 7} {b c x : Symbol} {u : Turing.TM0.Stmt Symbol}
    (h : fillAction (s,symbolIndex b) x=some ((t,symbolIndex c),u)) :
    fillMachine (fillLabel s b) x=some (fillLabel t c,u) := by simp [fillMachine,fillLabel,h]

private theorem right (s t : Fin 7) (b c x : Symbol) (L R : List Symbol) (p : ℤ)
    (h : fillAction (s,symbolIndex b) x=some ((t,symbolIndex c),.move .right)) :
    advance fillMachine (fillCfg s b L (x::R) p)=some (fillCfg t c (x::L) R (p+1)) := by
  simp [advance,Turing.TM0.step,displacement,fillCfg,show (Turing.Tape.mk₂ L (x::R)).head=x from rfl,label h]
  rfl

private theorem left (s t : Fin 7) (b c x : Symbol) (L R : List Symbol) (p : ℤ)
    (h : fillAction (s,symbolIndex b) x=some ((t,symbolIndex c),.move .left)) :
    advance fillMachine (fillCfg s b L (x::R) p)=some (back t c L (x::R) (p-1)) := by
  simp [advance,Turing.TM0.step,displacement,fillCfg,back,show (Turing.Tape.mk₂ L (x::R)).head=x from rfl,label h,Int.sub_eq_add_neg]

private theorem write (s t : Fin 7) (b c x y : Symbol) (L R : List Symbol) (p : ℤ)
    (h : fillAction (s,symbolIndex b) x=some ((t,symbolIndex c),.write y)) :
    advance fillMachine (fillCfg s b L (x::R) p)=some (fillCfg t c L (y::R) p) := by
  simp [advance,Turing.TM0.step,displacement,fillCfg,show (Turing.Tape.mk₂ L (x::R)).head=x from rfl,label h]
  rfl


private theorem fillForward (xs L : List Symbol) (p lo hi : ℤ)
    (clean : Symbol.blank∉xs) (low : lo≤p) (high : p+2*(xs.length:ℤ)≤hi) :
    Segment fillMachine lo hi (fillCfg 0 .blank L (queryTrack xs) p) (3*xs.length)
      (fillCfg 0 .blank ((filledTrack xs).reverse++L) [] (p+2*(xs.length:ℤ))) := by
  induction xs generalizing L p with
  | nil =>
    simpa [queryTrack,filledTrack] using (Segment.stop (M:=fillMachine) (fillCfg 0 .blank L [] p)
      (show lo≤p ∧ p≤hi from ⟨low,by simpa using high⟩))
  | cons x xs ih =>
    let R := queryTrack xs
    have hx : x≠.blank := fun eq => clean (by simp [eq])
    have tail := ih (x::x::L) (p+2) (fun h => clean (List.mem_cons_of_mem _ h)) (by omega) (by simp at high; omega)
    have move := right 0 1 .blank x x L (.blank::R) p (by simp [fillAction,hx,symbolIndex])
    have store := write 1 2 x .blank .blank x (x::L) R (p+1) (by cases x <;> rfl)
    have next := right 2 0 .blank .blank x (x::L) R (p+1) rfl
    rw [show p+1+1=p+2 by omega] at next
    have bounds : p+2≤hi := by simp at high; omega
    have run := Segment.cons (M:=fillMachine) (lo:=lo) (hi:=hi) (show lo≤p ∧ p≤hi by omega) move
      (Segment.cons (show lo≤p+1 ∧ p+1≤hi by omega) store
        (Segment.cons (show lo≤p+1 ∧ p+1≤hi by omega) next tail))
    convert run using 1 <;> simp [queryTrack,filledTrack,R,List.append_assoc] <;> first | omega | (congr 1 <;> omega)

private theorem returnLeft (xs R : List Symbol) (p lo hi : ℤ) (clean : Symbol.blank∉xs)
    (low : lo≤p-2*(xs.length:ℤ)) (high : p≤hi) :
    Segment fillMachine lo hi (back 3 .blank (filledTrack xs) R p) (2*xs.length)
      (back 3 .blank [] ((filledTrack xs).reverse++R) (p-2*(xs.length:ℤ))) := by
  induction xs generalizing R p with
  | nil =>
    simpa [filledTrack] using (Segment.stop (M:=fillMachine) (back 3 .blank [] R p)
      (show lo≤p ∧ p≤hi from ⟨by simpa using low,high⟩))
  | cons x xs ih =>
    let L := filledTrack xs
    have hx : x≠.blank := fun eq => clean (by simp [eq])
    have tail := ih (x::x::R) (p-2) (fun h => clean (List.mem_cons_of_mem _ h)) (by simp at low; omega) (by omega)
    have first := left 3 4 .blank .blank x (x::L) R p (by simp [fillAction,symbolIndex,hx])
    have second := left 4 3 .blank .blank x L (x::R) (p-1) rfl
    rw [show p-1-1=p-2 by omega] at second
    rw [backCons] at first
    have bounds : lo≤p-2 := by simp at low; omega
    have run := Segment.cons (M:=fillMachine) (lo:=lo) (hi:=hi) (show lo≤p ∧ p≤hi by omega) first
      (Segment.cons (show lo≤p-1 ∧ p-1≤hi by omega) second tail)
    convert run using 1 <;> simp [L,filledTrack,List.append_assoc,backCons] <;> first | omega | (congr 1 <;> omega)

private theorem beginReturn (L : List Symbol) (p : ℤ) :
    advance fillMachine (fillCfg 0 .blank L [] p)=some (back 3 .blank L [] (p-1)) := by
  have instr : fillMachine (fillLabel 0 .blank) .blank=some (fillLabel 3 .blank,.move .left) := by
    apply label; rfl
  simp [advance,Turing.TM0.step,displacement,fillCfg,back,show (Turing.Tape.mk₂ L ([]:List Symbol)).head=.blank from rfl,instr,Int.sub_eq_add_neg]

private theorem endReturn (R : List Symbol) :
    advance fillMachine (back 3 .blank [] R (-1))=some (fillCfg 5 .blank [] R 0) := by
  have instr : fillMachine (fillLabel 3 .blank) .blank=some (fillLabel 5 .blank,.move .right) := by
    apply label; rfl
  have head : ((Turing.Tape.mk₂ [] R).move .left).head=.blank := by rfl
  simp [advance,Turing.TM0.step,displacement,fillCfg,back,head,instr]

private theorem finalStep (xs : List Symbol) :
    advance fillMachine (fillCfg 5 .blank [] (filledTrack xs) 0)=
      some ((⟨fillLabel 6 .blank,filledTape xs⟩ : Cfg 27),(1:ℤ)) := by
  have instr (x) : fillMachine (fillLabel 5 .blank) x=some (fillLabel 6 .blank,.move .right) := by
    apply label; rfl
  simp [advance,Turing.TM0.step,displacement,fillCfg,filledTape,instr]

private theorem reverseFilled (xs : List Symbol) : (filledTrack xs).reverse=filledTrack xs.reverse := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [filledTrack,List.reverse_append,List.append_assoc] using ih

end FillProof

theorem solution (word : List Ssc.Symbol) (clean : Ssc.Symbol.blank∉word) :
    let initial := Ssc.fillCfg 0 .blank [] (Ssc.queryTrack word) 0
    let finish := ((⟨Ssc.fillLabel 6 .blank,Ssc.filledTape word⟩ : Ssc.Cfg 27),(1:ℤ))
    Ssc.Segment Ssc.fillMachine (-1) (2*(word.length:ℤ)+1) initial (5*word.length+3) finish ∧
      Turing.TM0.step Ssc.fillMachine finish.1=none := by
  let n := word.length
  let hi := 2*(n:ℤ)+1
  have forward := FillProof.fillForward word [] 0 (-1) hi clean (by norm_num) (by dsimp [hi,n]; omega)
  have back := FillProof.returnLeft word.reverse [] (2*(n:ℤ)-1) (-1) hi (by simpa using clean)
    (by simp [n]) (by dsimp [hi]; omega)
  have eqLeft := FillProof.reverseFilled word
  have eqRight : (Ssc.filledTrack word.reverse).reverse=Ssc.filledTrack word := by simp [FillProof.reverseFilled]
  simp only [List.length_reverse,List.append_nil,eqRight] at back
  have num : 2*(n:ℤ)-1-2*(word.length:ℤ) = -1 := by dsimp [n]; omega
  rw [num] at back
  have ret := Ssc.Segment.cons (M:=Ssc.fillMachine) (lo:=(-1:ℤ)) (hi:=hi) (show -1≤(-1:ℤ) ∧ (-1:ℤ)≤hi by dsimp [hi]; omega)
    (FillProof.endReturn (Ssc.filledTrack word))
    (FillProof.oneStep (FillProof.finalStep word) (by dsimp [Ssc.fillCfg,hi]; omega) (by dsimp [hi]; omega))
  have turn := FillProof.beginReturn (Ssc.filledTrack word).reverse (2*n)
  rw [eqLeft] at turn
  have tail := Ssc.Segment.cons (show (-1:ℤ)≤2*(n:ℤ) ∧ 2*(n:ℤ)≤hi by dsimp [hi]; omega) turn (FillProof.joined back ret)
  simp only [List.append_nil,zero_add,eqLeft] at forward
  have run := FillProof.joined forward tail
  refine ⟨?_,?_⟩
  · convert run using 1 <;> omega
  · simp [Turing.TM0.step,Ssc.fillMachine,Ssc.fillLabel,Ssc.fillAction]
