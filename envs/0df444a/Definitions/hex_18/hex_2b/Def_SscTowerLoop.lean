-- Prove2me | Definitions.hex_18.hex_2b.Def_SscTowerLoop
-- name    : SscTowerLoop
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:12:24.300625+00:00
-- url     : https://prove2.me/theorems/182bc199-e6c7-54ab-92cd-66431628b9e0
-- title:
--   Powers and Newton iteration
-- statement:
--   Bounded iteration of modular multiplication and Newton inversion on the encoded two-level ring.

import Definitions.hex_bd.hex_b2.Def_SscGridHorner
import Definitions.hex_6e.hex_70.Def_SscWordInputs

namespace Ssc.D1.TowerLoop

open WordCode WordCode.WordFunction TowerFunction

def step (newton : Bool) (w : List Bool) (p ell : ℕ) (one x acc : List Bool) :=
  if newton then applyWord .mul w p ell acc (applyWord .sub w p ell
      (applyWord .add w p ell one one) (applyWord .mul w p ell x acc))
  else applyWord .mul w p ell acc x

def next (newton : Bool) (s : Store 8) := step newton (s 2) (s 3).length (s 4).length (s 5) (s 6) (s 1)

def traverse (newton : Bool) (s : Store 6) :=
  WordFold.run (next newton) s (s 3) (s 5).length (GridSample.blockSize (s 0) (s 1).length (s 2).length)

def machine (newton : Bool) : Routine (traverse newton) := by
  let w := argument (2:Fin 8)
  let p := size (argument (3:Fin 8))
  let e := size (argument (4:Fin 8))
  let one := argument (5:Fin 8)
  let x := argument (6:Fin 8)
  let acc := argument (1:Fin 8)
  let f : Routine (next newton) := if h : newton then
    (TowerFunction.call .mul w p e acc (TowerFunction.call .sub w p e (TowerFunction.call .add w p e one one) (TowerFunction.call .mul w p e x acc))).convert (fun s=>by simp [next,step,h])
    else (TowerFunction.call .mul w p e acc x).convert (fun s=>by simp [next,step,h])
  let width := times (size (argument (2:Fin 6))) (times (size (argument (0:Fin 6))) (size (argument (1:Fin 6))))
  exact WordFold.routine f (argument 3) (size (argument 5)) width

def value {X : Type} (newton : Bool) (ops : RingCode X) (one x : X) (i : ℕ) :=
  if newton then ops.refineInverse one x i one else ops.power one x i

theorem evaluateStep (sound : Sound) {d k p : ℕ} (w : Fin (d+1)→Bool) (one x : SampleBlock d k (p+1)) (i : ℕ) (kind : Bool) :
    let enc := (TapeCodec.block d k (p+1)).write
    let ops := RingCode.tower (t:=k) (p+1) (RingCode.bitVector w)
    step kind (List.ofFn w) (p+1) (k+1) (enc one) (enc x) (enc (value kind ops one x i))=enc (value kind ops one x (i+1)) := by
  dsimp only
  cases kind with
  | false =>
    simp only [value,step,Bool.false_eq_true,if_false,RingCode.power]
    exact applied sound .mul d k p w _ x
  | true =>
    simp only [value,step,if_true]
    simp only [applied sound,WordRing.act]; rfl

theorem run (sound : Sound) {d k p : ℕ} (w : Fin (d+1)→Bool) (one x : SampleBlock d k (p+1)) (n : ℕ) (newton : Bool) :
    let low := RingCode.bitVector (p:=p+1) w
    let ops := RingCode.tower (t:=k) (p+1) low
    let enc := (TapeCodec.block d k (p+1)).write
    traverse newton ![List.ofFn w,natWord (p+1),natWord (k+1),enc one,enc x,natWord n]=enc (value newton ops one x n) := by
  let low := RingCode.bitVector (p:=p+1) w
  let ops := RingCode.tower (t:=k) (p+1) low
  let enc := (TapeCodec.block d k (p+1)).write
  let u := fun j=>enc (value newton ops one x j)
  let cap := GridSample.blockSize (List.ofFn w) (p+1) (k+1)
  let s : Store 6 := ![List.ofFn w,natWord (p+1),natWord (k+1),enc one,enc x,natWord n]
  have seed : enc one=u 0 := by cases newton <;> rfl
  have go (i : ℕ) (_ : i<n) : next newton (Fin.cons (natWord i) (Fin.cons (u i) s))=u (i+1) := by
    change step newton (List.ofFn w) (natWord (p+1)).length (natWord (k+1)).length (enc one) (enc x) (u i)=_
    simp only [lengthNat]; exact evaluateStep sound w one x i newton
  have fits (i : ℕ) (_ : i≤n) : (u i).length≤cap := by
    rw [show cap=(k+1)*((d+1)*(p+1)) by simp [cap,GridSample.blockSize]]
    exact (GridSample.blockLength _).le
  change WordFold.run (next newton) s (enc one) (natWord n).length
    (GridSample.blockSize (List.ofFn w) (natWord (p+1)).length (natWord (k+1)).length)=u n
  simp only [lengthNat]; rw [seed]; exact WordFold.trace _ _ _ n cap go fits

def applyWords (newton : Bool) (w : List Bool) (p ell : ℕ) (one x : List Bool) (i : ℕ) :=
  traverse newton ![w,natWord p,natWord ell,one,x,natWord i]

def compute {n} {w one x : Store n→List Bool} {p ell i : Store n→ℕ} (newton : Bool) (W : Routine w)
    (P : Number p) (E : Number ell) (U : Routine one) (X : Routine x) (I : Number i) :
    Routine (fun s=>applyWords newton (w s) (p s) (ell s) (one s) (x s) (i s)) :=
  (Inputs.cons W (Inputs.cons P (Inputs.cons E (Inputs.cons U (Inputs.cons X (Inputs.cons I Inputs.nil)))))).apply (machine newton)

end Ssc.D1.TowerLoop


