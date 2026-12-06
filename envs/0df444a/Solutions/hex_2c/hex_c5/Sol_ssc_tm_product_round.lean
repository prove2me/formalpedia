-- Prove2me | solution 1 for ssc_tm_product_round
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:45.709557+00:00
-- url     : https://prove2.me/submissions/85ca22c3-c54e-4d0b-8db6-c562a13c3cbd

import Definitions.hex_c5.hex_61.Def_SscProduct
namespace ProductProof
open Ssc

private abbrev cfg (s : ProductControl) (L R : List Symbol) (p : ℤ) : Cfg 87 × ℤ := (⟨productLabels s,Turing.Tape.mk₂ L R⟩,p)

private theorem tapeLeft (L R : List Symbol) (x : Symbol) :
    (Turing.Tape.mk₂ (x::L) R).move .left=Turing.Tape.mk₂ L (x::R) := by
  simp [Turing.Tape.mk₂,Turing.Tape.move_left_mk',Turing.ListBlank.tail_mk,Turing.ListBlank.head_mk,Turing.ListBlank.cons_mk]

private theorem actionAt (s u : ProductControl) (x : Symbol) (a : Turing.TM0.Stmt Symbol)
    (h : productAction s x=some (u,a)) : productRoundMachine (productLabels s) x=some (productLabels u,a) := by
  simp [productRoundMachine,h]

private theorem moveRight (s u : ProductControl) (L R : List Symbol) (x : Symbol) (p : ℤ)
    (h : productAction s x=some (u,.move .right)) :
    advance productRoundMachine (cfg s L (x::R) p)=some (cfg u (x::L) R (p+1)) := by
  simp [advance,Turing.TM0.step,displacement,cfg,show (Turing.Tape.mk₂ L (x::R)).head=x from rfl,
    actionAt s u x _ h]
  rfl

private theorem moveLeft (s u : ProductControl) (L R : List Symbol) (l x : Symbol) (p : ℤ)
    (h : productAction s x=some (u,.move .left)) :
    advance productRoundMachine (cfg s (l::L) (x::R) p)=some (cfg u L (l::x::R) (p-1)) := by
  simp [advance,Turing.TM0.step,displacement,cfg,show (Turing.Tape.mk₂ (l::L) (x::R)).head=x from rfl,
    actionAt s u x _ h,tapeLeft,Int.sub_eq_add_neg]

private theorem writeCell (s u : ProductControl) (L R : List Symbol) (x b : Symbol) (p : ℤ)
    (h : productAction s x=some (u,.write b)) :
    advance productRoundMachine (cfg s L (x::R) p)=some (cfg u L (b::R) p) := by
  simp [advance,Turing.TM0.step,displacement,cfg,show (Turing.Tape.mk₂ L (x::R)).head=x from rfl,
    actionAt s u x _ h]
  rfl

private theorem forwardRun (xs : List ProductRow) (flag prev carry : Bool) (L suffix : List Symbol)
    (p lo hi : ℤ) (low : lo≤p) (high : p+3*(xs.length:ℤ)≤hi) :
    let out := forwardRows xs flag prev carry
    Segment productRoundMachine lo hi
      (cfg (2,flag,prev,carry) L (productWord xs++ .sep::suffix) p) (5*xs.length)
      (cfg (2,flag,out.2.1,out.2.2) ((productWord out.1).reverse++L) (.sep::suffix) (p+3*(xs.length:ℤ))) := by
  induction xs generalizing prev carry L p with
  | nil =>
    simpa [forwardRows,productWord] using Segment.stop (M:=productRoundMachine)
      (cfg (2,flag,prev,carry) L (.sep::suffix) p) (show lo≤p ∧ p≤hi by simpa using And.intro low high)
  | cons row xs ih =>
    obtain ⟨y,x,a⟩ := row
    let R := productWord xs++ .sep::suffix
    let sum := bitSum (flag && x) a carry
    let next := bitCarry (flag && x) a carry
    have e0 := moveRight (2,flag,prev,carry) (3,flag,prev,carry) L (bit x::bit a::R) (bit y) p (by cases y <;> rfl)
    have e1 := writeCell (3,flag,prev,carry) (4,flag,x,carry) (bit y::L) (bit a::R) (bit x) (bit prev) (p+1) (by cases x <;> rfl)
    have e2 := moveRight (4,flag,x,carry) (5,flag,x,carry) (bit y::L) (bit a::R) (bit prev) (p+1) rfl
    have e3 := writeCell (5,flag,x,carry) (6,flag,x,next) (bit prev::bit y::L) R (bit a) (bit sum) (p+1+1) (by cases a <;> rfl)
    have e4 := moveRight (6,flag,x,next) (2,flag,x,next) (bit prev::bit y::L) R (bit sum) (p+1+1) rfl
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at high
    have tail := ih x next (bit sum::bit prev::bit y::L) (p+1+1+1) (by omega) (by omega)
    have b0 : lo≤p ∧ p≤hi := by omega
    have b1 : lo≤p+1 ∧ p+1≤hi := by omega
    have b2 : lo≤p+1+1 ∧ p+1+1≤hi := by omega
    have run := Segment.cons b0 e0 (Segment.cons b1 e1 (Segment.cons b1 e2 (Segment.cons b2 e3 (Segment.cons b2 e4 tail))))
    have pos : p+1+1+1+3*(xs.length:ℤ)=p+3*((xs.length+1:ℕ):ℤ) := by push_cast; ring
    simpa [forwardRows,productWord,productBytes,R,sum,next,pos,List.append_assoc,Nat.mul_succ] using run

private def backWord (rows : List ProductRow) := rows.flatMap (fun v => (productBytes v).reverse)
private abbrev backCfg (carry seen : Bool) (L R : List Symbol) (p : ℤ) : Cfg 87 × ℤ :=
  (⟨productLabel 7 carry seen false,(Turing.Tape.mk₂ L R).move .left⟩,p)

private theorem backwardRun (xs : List ProductRow) (carry seen : Bool) (prefixTape R : List Symbol)
    (p lo hi : ℤ) (low : lo≤p-3*(xs.length:ℤ)) (high : p≤hi) :
    let out := backwardRows xs carry seen
    Segment productRoundMachine lo hi
      (backCfg carry seen (backWord xs++ .sep::prefixTape) R p) (4*xs.length)
      (cfg (7,out.2.1,out.2.2,false) prefixTape (.sep::(productWord out.1.reverse++R)) (p-3*(xs.length:ℤ))) := by
  induction xs generalizing carry seen R p with
  | nil =>
    simpa [backwardRows,productWord,backWord,backCfg,cfg,productLabel,tapeLeft] using Segment.stop (M:=productRoundMachine)
      (cfg (7,carry,seen,false) prefixTape (.sep::R) p) (show lo≤p ∧ p≤hi by simpa using And.intro low high)
  | cons row xs ih =>
    obtain ⟨y,x,a⟩ := row
    let L := backWord xs++ .sep::prefixTape
    let next := seen || carry
    have e0 := moveLeft (7,carry,seen,false) (8,carry,seen,false) (bit y::L) R (bit x) (bit a) p (by cases a <;> rfl)
    have e1 := moveLeft (8,carry,seen,false) (9,carry,seen,false) L (bit a::R) (bit y) (bit x) (p-1) rfl
    have e2 := writeCell (9,carry,seen,false) (10,y,next,false) L (bit x::bit a::R) (bit y) (bit carry) (p-1-1) (by cases y <;> rfl)
    have e3 : advance productRoundMachine (cfg (10,y,next,false) L (bit carry::bit x::bit a::R) (p-1-1)) =
        some (backCfg y next L (bit carry::bit x::bit a::R) (p-1-1-1)) := by
      simp [advance,Turing.TM0.step,displacement,backCfg,productLabel,
        show (Turing.Tape.mk₂ L (bit carry::bit x::bit a::R)).head=bit carry from rfl,
        actionAt (10,y,next,false) (7,y,next,false) (bit carry) (.move .left) rfl,Int.sub_eq_add_neg]
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at low
    have tail := ih y next (bit carry::bit x::bit a::R) (p-1-1-1) (by omega) (by omega)
    have b0 : lo≤p ∧ p≤hi := by omega
    have b1 : lo≤p-1 ∧ p-1≤hi := by omega
    have b2 : lo≤p-1-1 ∧ p-1-1≤hi := by omega
    have run := Segment.cons b0 e0 (Segment.cons b1 e1 (Segment.cons b2 e2 (Segment.cons b2 e3 tail)))
    have pos : p-1-1-1-3*(xs.length:ℤ)=p-3*((xs.length+1:ℕ):ℤ) := by push_cast; ring
    simpa [backwardRows,backWord,backCfg,cfg,productLabel,productWord,productBytes,L,next,pos,tapeLeft,
      List.append_assoc,Nat.mul_succ] using run

end ProductProof

namespace ProductProof
open Ssc

private theorem fwdLength (rows : List ProductRow) (flag prev carry : Bool) :
    (forwardRows rows flag prev carry).1.length=rows.length := by
  induction rows generalizing prev carry with
  | nil => rfl
  | cons r rs ih => simp [forwardRows,ih]

private theorem backLength (rows : List ProductRow) (carry seen : Bool) :
    (backwardRows rows carry seen).1.length=rows.length := by
  induction rows generalizing carry seen with
  | nil => rfl
  | cons r rs ih => simp [backwardRows,ih]

private theorem backReverse (rows : List ProductRow) : backWord rows.reverse=(productWord rows).reverse := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp [backWord,productWord,List.reverse_append] at ih ⊢
    exact ih

private theorem join {q : ℕ} {M : Machine q} {lo hi : ℤ} {x y z : Cfg q × ℤ} {t u : ℕ}
    (first : Segment M lo hi x t y) (second : Segment M lo hi y u z) : Segment M lo hi x (t+u) z := by
  induction first with
  | stop _ _ => simpa using second
  | cons bounds action rest ih => simpa [Nat.succ_add] using Segment.cons bounds action (ih second)

private theorem roundRun (rows : List ProductRow) (L suffix : List Symbol) (base : ℤ) :
    let out := productPass rows
    let hi := base+3*(rows.length:ℤ)+1
    let finish := productCfg 7 out.2.1 out.2.2 false L (.sep::productWord out.1++ .sep::suffix) base
    Segment productRoundMachine base hi
      (productCfg 0 false false false L (.sep::productWord rows++ .sep::suffix) base)
      (9*rows.length+3) finish ∧ Turing.TM0.step productRoundMachine finish.1=none := by
  let flag := (rows.head?.map Prod.fst).getD false
  let front := forwardRows rows flag false false
  let back := backwardRows front.1.reverse false false
  let n := rows.length
  let hi := base+3*(n:ℤ)+1
  let R := productWord rows++ .sep::suffix
  have e0 := moveRight (0,false,false,false) (1,false,false,false) L R .sep base rfl
  have e1 : advance productRoundMachine (cfg (1,false,false,false) (.sep::L) R (base+1)) =
      some (cfg (2,flag,false,false) (.sep::L) R (base+1)) := by
    cases rows with
    | nil => exact writeCell _ _ _ _ .sep .sep _ rfl
    | cons row rs =>
      obtain ⟨y,x,a⟩ := row
      exact writeCell _ _ _ _ (bit y) (bit y) _ (by cases y <;> rfl)
  have forward := forwardRun rows flag false false (.sep::L) suffix (base+1) base hi (by omega) (by dsimp [hi,n]; omega)
  let reversed := (productWord front.1).reverse++(.sep::L)
  have flip : advance productRoundMachine (cfg (2,flag,front.2.1,front.2.2) reversed (.sep::suffix) hi) =
      some (backCfg false false reversed (.sep::suffix) (hi-1)) := by
    simp [advance,Turing.TM0.step,displacement,backCfg,productLabel,
      show (Turing.Tape.mk₂ reversed (.sep::suffix)).head=.sep from rfl,
      actionAt (2,flag,front.2.1,front.2.2) (7,false,false,false) .sep (.move .left) rfl,Int.sub_eq_add_neg]
  have size : front.1.reverse.length=n := by simp [front,n,fwdLength]
  have backRun := backwardRun front.1.reverse false false L (.sep::suffix) (hi-1) base hi (by rw [size]; dsimp [hi]; omega) (by omega)
  rw [backReverse,size,show hi-1-3*(n:ℤ)=base by dsimp [hi]; omega] at backRun
  have stepBack := Segment.cons (show base≤hi ∧ hi≤hi by dsimp [hi]; omega) flip backRun
  have pos : base+1+3*(rows.length:ℤ)=hi := by dsimp [hi,n]; omega
  rw [pos] at forward
  have all := Segment.cons (show base≤base ∧ base≤hi by dsimp [hi]; omega) e0
    (Segment.cons (show base≤base+1 ∧ base+1≤hi by dsimp [hi]; omega) e1 (join forward stepBack))
  have ticks : 5*rows.length+(4*n+1)+1+1=9*rows.length+3 := by dsimp [n]; omega
  refine ⟨?_,?_⟩
  · simpa only [ticks,productCfg,productLabel,productPass,front,back,flag,cfg,R,hi,n,List.cons_append,List.append_assoc] using all
  · change Turing.TM0.step productRoundMachine
      ⟨productLabels (7,back.2.1,back.2.2,false),Turing.Tape.mk₂ L (.sep::(productWord back.1.reverse++ .sep::suffix))⟩=none
    simp [Turing.TM0.step,productRoundMachine,productAction,
      show (Turing.Tape.mk₂ L (.sep::(productWord back.1.reverse++ .sep::suffix))).head=.sep from rfl]

end ProductProof

namespace ProductProof
open Ssc

private def digit (v : Bool) : ℕ := if v then 1 else 0

private theorem digitBound (v : Bool) : digit v≤1 := by cases v <;> decide

private theorem bitsAppend (l r : List Bool) : bitsValue (l++r)=bitsValue l+2^l.length*bitsValue r := by
  induction l with
  | nil => simp [bitsValue]
  | cons v l ih =>
    simp only [List.cons_append,List.length_cons,pow_succ]
    change digit v+2*bitsValue (l++r)=digit v+2*bitsValue l+(2^l.length*2)*bitsValue r
    rw [ih]
    ring

private theorem yLast (l : List ProductRow) (y x a : Bool) :
    productY (l++[(y,x,a)])=productY l+2^l.length*digit y := by
  unfold productY
  rw [List.map_append,bitsAppend,List.length_map]
  rfl
private theorem xLast (l : List ProductRow) (y x a : Bool) :
    productX (l++[(y,x,a)])=productX l+2^l.length*digit x := by
  unfold productX
  rw [List.map_append,bitsAppend,List.length_map]
  rfl
private theorem aLast (l : List ProductRow) (y x a : Bool) :
    productA (l++[(y,x,a)])=productA l+2^l.length*digit a := by
  unfold productA
  rw [List.map_append,bitsAppend,List.length_map]
  rfl

private theorem forwardValue (rows : List ProductRow) (flag prev carry : Bool) :
    let result := forwardRows rows flag prev carry
    result.1.length=rows.length ∧ productY result.1=productY rows ∧
    productX result.1+digit result.2.1*2^rows.length=2*productX rows+digit prev ∧
    productA result.1+digit result.2.2*2^rows.length=productA rows+digit flag*productX rows+digit carry := by
  induction rows generalizing prev carry with
  | nil => simp [forwardRows,productX,productY,productA,bitsValue]
  | cons row rs ih =>
    obtain ⟨y,x,a⟩ := row
    let sum := bitSum (flag && x) a carry
    let c := bitCarry (flag && x) a carry
    let tail := forwardRows rs flag x c
    obtain ⟨len,yv,xv,av⟩ := ih x c
    have bits : digit sum+2*digit c=digit flag*digit x+digit a+digit carry := by
      cases flag <;> cases x <;> cases a <;> cases carry <;> decide
    change (tail.1.length+1=rs.length+1) ∧ (digit y+2*productY tail.1=digit y+2*productY rs) ∧
      (digit prev+2*productX tail.1+digit tail.2.1*2^(rs.length+1)=2*(digit x+2*productX rs)+digit prev) ∧
      digit sum+2*productA tail.1+digit tail.2.2*2^(rs.length+1)=
        digit a+2*productA rs+digit flag*(digit x+2*productX rs)+digit carry
    refine ⟨congrArg (·+1) len,by rw [show productY tail.1=productY rs from yv],?_,?_⟩
    · change productX tail.1+digit tail.2.1*2^rs.length=2*productX rs+digit x at xv
      rw [pow_succ,←Nat.mul_assoc]
      omega
    · change productA tail.1+digit tail.2.2*2^rs.length=productA rs+digit flag*productX rs+digit c at av
      rw [pow_succ,←Nat.mul_assoc,Nat.mul_add (digit flag),show digit flag*(2*productX rs)=2*(digit flag*productX rs) by ring]
      omega

private theorem backValue (rows : List ProductRow) (next seen : Bool) :
    let result := backwardRows rows next seen
    result.1.length=rows.length ∧ productX result.1.reverse=productX rows.reverse ∧
    productA result.1.reverse=productA rows.reverse ∧
    2*productY result.1.reverse+digit result.2.1=productY rows.reverse+2^rows.length*digit next ∧
    (result.2.2=true ↔ seen=true ∨ 0<productY result.1.reverse) := by
  induction rows generalizing next seen with
  | nil => simp [backwardRows,productX,productY,productA,bitsValue]
  | cons row rs ih =>
    obtain ⟨y,x,a⟩ := row
    let tail := backwardRows rs y (seen || next)
    obtain ⟨len,xv,av,yv,flag⟩ := ih y (seen || next)
    simp only [backwardRows,List.reverse_cons,List.length_cons]
    change tail.1.length+1=rs.length+1 ∧
      productX (tail.1.reverse++[(next,x,a)])=productX (rs.reverse++[(y,x,a)]) ∧
      productA (tail.1.reverse++[(next,x,a)])=productA (rs.reverse++[(y,x,a)]) ∧
      2*productY (tail.1.reverse++[(next,x,a)])+digit tail.2.1=productY (rs.reverse++[(y,x,a)])+2^(rs.length+1)*digit next ∧
      (tail.2.2=true ↔ seen=true ∨ 0<productY (tail.1.reverse++[(next,x,a)]))
    change tail.1.length=rs.length at len
    change productX tail.1.reverse=productX rs.reverse at xv
    change productA tail.1.reverse=productA rs.reverse at av
    change 2*productY tail.1.reverse+digit tail.2.1=productY rs.reverse+2^rs.length*digit y at yv
    change tail.2.2=true ↔ (seen || next)=true ∨ 0<productY tail.1.reverse at flag
    simp only [xLast,aLast,yLast,List.length_reverse,len,xv,av,true_and]
    constructor
    · rw [pow_succ,show (2^rs.length*2)*digit next=2*(2^rs.length*digit next) by ring]
      omega
    · rw [flag]
      have pos : 0<2^rs.length := Nat.two_pow_pos _
      cases seen <;> cases next <;> simp [digit]

private theorem yParity (rows : List ProductRow) : productY rows % 2=digit ((rows.head?.map Prod.fst).getD false) := by
  cases rows with
  | nil => rfl
  | cons r rs =>
    obtain ⟨y,x,a⟩ := r
    change (digit y+2*productY rs)%2=digit y
    have b := digitBound y
    omega

private theorem passValue (rows : List ProductRow) :
    let out := productPass rows
    out.1.length=rows.length ∧ productY out.1=productY rows/2 ∧
      (out.2.2=true ↔ 0<productY out.1) ∧
      (productA out.1+productX out.1*productY out.1)%(2^rows.length)=
        (productA rows+productX rows*productY rows)%(2^rows.length) := by
  let on := (rows.head?.map Prod.fst).getD false
  let first := forwardRows rows on false false
  let back := backwardRows first.1.reverse false false
  let result := back.1.reverse
  have fwd := forwardValue rows on false false
  change first.1.length=rows.length ∧ productY first.1=productY rows ∧
      productX first.1+digit first.2.1*2^rows.length=2*productX rows+0 ∧
      productA first.1+digit first.2.2*2^rows.length=productA rows+digit on*productX rows+0 at fwd
  obtain ⟨length,y0,x0,a0⟩ := fwd
  have ret := backValue first.1.reverse false false
  change back.1.length=first.1.reverse.length ∧ productX result=productX first.1.reverse.reverse ∧
    productA result=productA first.1.reverse.reverse ∧
    2*productY result+digit back.2.1=productY first.1.reverse.reverse+2^first.1.reverse.length*0 ∧
    (back.2.2=true ↔ false=true ∨ 0<productY result) at ret
  simp only [List.reverse_reverse,List.length_reverse,length,Nat.mul_zero,Nat.add_zero,Bool.false_eq_true,false_or] at ret
  obtain ⟨bl,x1,a1,y1,flag⟩ := ret
  rw [y0] at y1
  have b := digitBound back.2.1
  have par : productY rows%2=digit on := yParity rows
  have yrel : productY rows=2*productY result+digit on := by omega
  have rowlen : result.length=rows.length := by simpa [result] using bl
  refine ⟨rowlen,by change productY result=productY rows/2; omega,flag,?_⟩
  let m := 2^rows.length
  have xa : productX result ≡ 2*productX rows [MOD m] := by
    rw [x1]
    change productX first.1%m=(2*productX rows)%m
    change productX first.1+digit first.2.1*m=2*productX rows+0 at x0
    rw [Nat.add_zero] at x0
    rw [←x0,Nat.add_mul_mod_self_right]
  have aa : productA result ≡ productA rows+digit on*productX rows [MOD m] := by
    rw [a1]
    change productA first.1%m=(productA rows+digit on*productX rows)%m
    change productA first.1+digit first.2.2*m=productA rows+digit on*productX rows+0 at a0
    rw [Nat.add_zero] at a0
    rw [←a0,Nat.add_mul_mod_self_right]
  have combined := aa.add (xa.mul_right (productY result))
  have changeValue : productA rows+digit on*productX rows+2*productX rows*productY result = productA rows+productX rows*productY rows := by
    rw [yrel]
    ring
  exact changeValue ▸ combined

end ProductProof

theorem solution (rows : List Ssc.ProductRow) (L suffix : List Ssc.Symbol) (base : ℤ) :
    let out := Ssc.productPass rows
    let hi := base+3*(rows.length:ℤ)+1
    let finish := Ssc.productCfg 7 out.2.1 out.2.2 false L (.sep::Ssc.productWord out.1++ .sep::suffix) base
    Ssc.Segment Ssc.productRoundMachine base hi
      (Ssc.productCfg 0 false false false L (.sep::Ssc.productWord rows++ .sep::suffix) base) (9*rows.length+3) finish ∧
    Turing.TM0.step Ssc.productRoundMachine finish.1=none ∧
    out.1.length=rows.length ∧ Ssc.productY out.1=Ssc.productY rows/2 ∧
    (out.2.2=true ↔ 0<Ssc.productY out.1) ∧
    (Ssc.productA out.1+Ssc.productX out.1*Ssc.productY out.1)%(2^rows.length)=
      (Ssc.productA rows+Ssc.productX rows*Ssc.productY rows)%(2^rows.length) := by
  have run := ProductProof.roundRun rows L suffix base
  exact ⟨run.1,run.2,ProductProof.passValue rows⟩
