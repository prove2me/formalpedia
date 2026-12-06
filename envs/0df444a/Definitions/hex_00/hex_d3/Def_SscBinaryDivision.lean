-- Prove2me | Definitions.hex_00.hex_d3.Def_SscBinaryDivision
-- name    : SscBinaryDivision
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:07:55.057333+00:00
-- url     : https://prove2.me/theorems/00d3c873-f2fd-58f8-bd95-59b1a23b91fe
-- title:
--   Binary long division
-- statement:
--   Scans a dividend from its most significant bit and returns the binary quotient and remainder in a polynomial-size frame, including division by zero.

import Definitions.hex_68.hex_e7.Def_SscBinaryCompare
import Definitions.hex_ed.hex_11.Def_SscWordIteration

namespace Ssc.D1.BinaryDivision

open WordCode WordCode.WordFunction WordCode.WordRecords WordCode.WordIteration BinaryMagnitude

def state (y todo q r : List Bool) := framed y (framed todo (framed q r))

def candidate (y : List Bool) (b : Bool) (r : List Bool) :=
  decide (bitsValue y≤bitsValue (b::r))

def residual (y : List Bool) (b : Bool) (r : List Bool) :=
  WordChunk.padded y.length (if candidate y b r then applyWord .sub (y.length+1) (b::r) y else b::r)

def step (s : List Bool) :=
  let y := start s
  let xs := start (rest s)
  let q := start (rest (rest s))
  let r := rest (rest (rest s))
  state y xs.tail (candidate y (top xs) r::q) (residual y (top xs) r)

def machine (sound : Sound) : Routine (fun s : Store 1=>step (s 0)) := by
  let w := argument (0:Fin 1)
  let y := firstWord w
  let xs := firstWord (tailWords w)
  let q := firstWord (tailWords (tailWords w))
  let r := tailWords (tailWords (tailWords w))
  let incoming := join (front xs) r
  let choose := atMost sound y incoming
  let delta := calculate .sub (plus (size y) (constant 1)) incoming y
  let nextR := pad (whenTrue choose delta incoming) (size y)
  let nextX : Routine (fun s : Store 1=>(start (rest (s 0))).tail) := (skip xs (constant 1)).convert (fun _=>List.drop_one)
  exact framedWord y (framedWord nextX (framedWord (join choose q) nextR))

@[simp] theorem stepState (y xs q r : List Bool) (b : Bool) :
    step (state y (b::xs) q r)=state y xs (candidate y b r::q) (residual y b r) := by
  simp only [step,state,(split ..).1,(split ..).2]; rfl

theorem sizeState (y xs q r : List Bool) : (state y xs q r).length=2*y.length+2*xs.length+2*q.length+r.length+3 := by
  simp [state,framed]; omega

def capacity (n m : ℕ) := 2*n+3*m+3

theorem moveCorrect (sound : Sound) (y : List Bool) (b : Bool) (q r : List Bool)
    (h : bitsValue r<bitsValue y) :
    let r' := residual y b r
    let q' := candidate y b r::q
    bitsValue r'<bitsValue y ∧
    bitsValue q'*bitsValue y+bitsValue r'=2*(bitsValue q*bitsValue y+bitsValue r)+(if b then 1 else 0) := by
  dsimp only
  let a := bitsValue (b::r)
  have key : a=(if b then 1 else 0)+2*bitsValue r := rfl
  have small : a<2*bitsValue y := by cases b <;> simp_all [key] <;> omega
  have below := WordCounter.below y
  have bound : a<2^(y.length+1) := by rw [pow_succ]; omega
  by_cases ge : bitsValue y≤a
  · have test : candidate y b r=true := decide_eq_true ge
    have sub := subtraction sound (y.length+1) (b::r) y ge bound
    have v : bitsValue (residual y b r)=a-bitsValue y := by
      rw [residual,test,if_pos rfl,padValue,sub]
      change bitsValue (applyWord .sub (y.length+1) (b::r) y)<_
      rw [sub]; change a-bitsValue y<_; omega
    rw [v,test]
    change a-bitsValue y<bitsValue y ∧ (1+2*bitsValue q)*bitsValue y+(a-bitsValue y)=_
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_add]
    omega
  · have test : candidate y b r=false := decide_eq_false ge
    have v : bitsValue (residual y b r)=a := by
      rw [residual,test]; simp only [Bool.false_eq_true,if_false]
      exact padValue _ _ (lt_trans (Nat.lt_of_not_ge ge) below)
    rw [v,test]
    change a<bitsValue y ∧ (0+2*bitsValue q)*bitsValue y+a=_
    rw [Nat.zero_add,Nat.mul_assoc,Nat.mul_add]; omega

def feed (a : ℕ) : List Bool→ℕ
  | [] => a
  | b::xs => feed (2*a+(if b then 1 else 0)) xs

theorem lastDigit (a : ℕ) (xs : List Bool) (b : Bool) : feed a (xs++[b])=2*feed a xs+(if b then 1 else 0) := by
  induction xs generalizing a with
  | nil => rfl
  | cons c xs ih => exact ih _

theorem feedReverse (x : List Bool) : feed 0 x.reverse=bitsValue x := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    rw [List.reverse_cons,lastDigit,ih]; change _=(if b then 1 else 0)+2*bitsValue xs; omega

theorem finish (sound : Sound) (y todo q r : List Bool) (cap : ℕ)
    (space : capacity (todo.length+q.length) y.length≤cap) (small : bitsValue r<bitsValue y) :
    ∃ Q R, repeated step cap todo.length (state y todo q r)=state y [] Q R ∧
      Q.length=q.length+todo.length ∧ R.length≤max y.length r.length ∧ bitsValue R<bitsValue y ∧
      bitsValue Q*bitsValue y+bitsValue R=feed (bitsValue q*bitsValue y+bitsValue r) todo := by
  induction todo generalizing q r with
  | nil => exact ⟨q,r,rfl,by simp,le_max_right ..,small,rfl⟩
  | cons b xs ih =>
    let c := candidate y b r
    let z := residual y b r
    have sz : z.length=y.length := WordChunk.length .. 
    have sc : capacity (xs.length+(c::q).length) y.length≤cap := by simpa [capacity,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using space
    have fit : (state y xs (c::q) z).length≤cap := by rw [sizeState,sz]; unfold capacity at sc; omega
    obtain ⟨qr,eq⟩ := moveCorrect sound y b q r small
    obtain ⟨Q,R,done,len,rlen,rem_,value⟩ := ih (c::q) z sc qr
    refine ⟨Q,R,?_,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using len,?_,rem_,?_⟩
    · rw [List.length_cons,repeated,stepState,List.take_of_length_le fit]; exact done
    · rw [sz,max_self] at rlen; exact rlen.trans (le_max_left ..)
    · change bitsValue (c::q)*bitsValue y+bitsValue z=_ at eq
      exact value.trans (congrArg (fun a=>feed a xs) eq)

def evaluate (x y : List Bool) :=
  if bitsValue y=0 then framed (WordChunk.padded x.length []) x
  else rest (rest (repeated step (capacity x.length y.length) x.length (state y x.reverse [] [])))

def routine {n} {x y : Store n→List Bool} (sound : Sound) (X : Routine x) (Y : Routine y) :
    Routine (fun s=>evaluate (x s) (y s)) := by
  let init := framedWord Y (framedWord (BinaryMagnitude.reverse X) (framedWord (literal []) (literal [])))
  let cap := plus (plus (times (constant 2) (size X)) (times (constant 3) (size Y))) (constant 3)
  let res := iterateWithin (machine sound) init cap (size X)
  let nilResult := framedWord (pad (literal []) (size X)) X
  apply (whenTrue (atMost sound Y (literal [])) nilResult (tailWords (tailWords res))).convert
  intro s
  change (if decide (bitsValue (y s)≤0) then _ else _)=_
  simp [evaluate,capacity,state]

theorem result (sound : Sound) (x y : List Bool) :
    bitsValue (start (evaluate x y))=bitsValue x/bitsValue y ∧ bitsValue (rest (evaluate x y))=bitsValue x%bitsValue y ∧
    (start (evaluate x y)).length=x.length ∧ (rest (evaluate x y)).length≤max x.length y.length := by
  by_cases zero : bitsValue y=0
  · simp only [evaluate,zero,if_pos,split, Nat.div_zero,Nat.mod_zero,WordChunk.length]
    exact ⟨padValue _ _ (by change 0<2^x.length; positivity),True.intro,True.intro,le_max_left ..⟩
  · obtain ⟨q,r,run,len,rlen,small,value⟩ := finish sound y x.reverse [] [] (capacity x.length y.length) (by simp) (by change 0<bitsValue y; omega)
    rw [show bitsValue []=0 from rfl,Nat.zero_mul,Nat.zero_add,feedReverse] at value
    have z : evaluate x y=framed q r := by
      simp only [evaluate,zero,if_false]
      have run' : repeated step (capacity x.length y.length) x.length (state y x.reverse [] [])=state y [] q r := by simpa using run
      rw [run']; simp only [state,(split ..).2]
    have qv : bitsValue x/bitsValue y=bitsValue q := by
      rw [←value,Nat.add_comm (bitsValue q*bitsValue y),Nat.add_mul_div_right _ _ (by omega : 0<bitsValue y),Nat.div_eq_of_lt small,Nat.zero_add]
    have rv : bitsValue x%bitsValue y=bitsValue r := by
      rw [←value,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt small]
    rw [z,(split ..).1,(split ..).2]
    refine ⟨qv.symm,rv.symm,by simpa using len,?_⟩
    exact (by simpa using rlen : r.length≤y.length).trans (le_max_right ..)

end Ssc.D1.BinaryDivision


