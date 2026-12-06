-- Prove2me | Definitions.hex_fd.hex_aa.Def_SscJetIteration
-- name    : SscJetIteration
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:12:50.888709+00:00
-- url     : https://prove2.me/theorems/fdaafcd2-8eeb-5e67-9849-da78102720a1
-- title:
--   Finite powers and inverse series on the tape
-- statement:
--   Bounded iteration implements polynomial powers and finite geometric inversion with explicit control of every intermediate array.

import Definitions.hex_0f.hex_7c.Def_SscJetUnits

namespace Ssc.D1.JetIteration

open WordCode WordFunction WordRecords JetTape JetBounds

def stage (inverse : Bool) (xs : List ℚ) (i : ℕ) :=
  if inverse then RationalJet.inverse xs i else RationalJet.ops.power [1] xs i

def next (inverse : Bool) (s : Store 4) :=
  if inverse then JetUnits.adjust false (JetProduct.evaluate (JetUnits.adjust true (s 2)) (s 1))
  else JetProduct.evaluate (s 1) (s 2)

def cap (x : List Bool) (steps : ℕ) := room ((length x+2)*steps+1) ((x.length+2)*steps)
def eval (inverse : Bool) (x : List Bool) (steps : ℕ) :=
  WordFold.run (next inverse) (![x,natWord steps] : Store 2) (array (if inverse then [] else [1])) steps (cap x steps)

noncomputable def multiply {n} {x y : Store n→List Bool} (alu : BinaryMagnitude.Sound) (X : Routine x) (Y : Routine y) :
    Routine (fun s=>JetProduct.evaluate (x s) (y s)) :=
  two (f:=fun s : Store 2=>JetProduct.evaluate (s 0) (s 1)) (JetProduct.routine alu) X Y

noncomputable def machine (inverse : Bool) (alu : BinaryMagnitude.Sound) :
    Routine (fun s : Store 2=>eval inverse (s 0) (s 1).length) := by
  let x := argument (2:Fin 4)
  let acc := argument (1:Fin 4)
  let step : Routine (next inverse) := if h : inverse then
    (JetUnits.routine alu false (multiply alu (JetUnits.routine alu true x) acc)).convert (fun s=>by simp [next,h])
    else (multiply alu acc x).convert (fun s=>by simp [next,h])
  let raw := argument (0:Fin 2)
  let i := size (argument (1:Fin 2))
  let len := plus (times (plus (size (firstWord raw)) (constant 2)) i) (constant 1)
  let bits := times (plus (size raw) (constant 2)) i
  let C := plus (times (plus (times (constant 14) (plus (times (constant 2) bits) (constant 1))) (constant 9)) len) (constant 1)
  let seed := literal (n:=2) (array (if inverse then [] else [1]))
  -- The fold's original second field can be any word of the specified length.
  let R := WordFold.routine step seed i C
  let cleaned := two (f:=fun s : Store 2=>WordFold.run (next inverse) s (array (if inverse then [] else [1])) (s 1).length (cap (s 0) (s 1).length))
    R raw i
  apply cleaned.convert
  intro s; simp [eval]

theorem nilEnvelope : Envelope [] 0 := by exact ⟨⟨1,by decide,by decide,by simp [RationalJet.common]⟩,by simp [RationalJet.mass]⟩
theorem unitEnvelope : Envelope [1] 0 := by exact ⟨⟨1,by decide,by decide,by simp [RationalJet.common]⟩,by simp [RationalJet.mass]⟩

theorem height (alg : JetProduct.Sound) (add : JetUnits.Sound) {xs w} (h : Envelope xs w) (i : ℕ) (inv : Bool) :
    Envelope (stage inv xs i) ((w+2)*i) := by
  cases inv with
  | false =>
    induction i with
    | zero => exact unitEnvelope
    | succ i ih =>
      have prod := JetProduct.productBound alg ih h
      apply enlarge prod
      rw [Nat.mul_succ]; omega
  | true =>
    induction i with
    | zero => exact nilEnvelope
    | succ i ih =>
      let minus := JetUnits.growth add h true
      let times := JetProduct.productBound alg minus ih
      have plus := JetUnits.growth add times false
      apply enlarge plus
      rw [Nat.mul_succ]; omega

theorem degree (xs : List ℚ) (i : ℕ) (inv : Bool) :
    (stage inv xs i).length≤(xs.length+2)*i+1 := by
  cases inv with
  | false =>
    induction i with
    | zero => simp [stage,RingCode.power]
    | succ i ih =>
      change (RationalJet.mul (stage false xs i) xs).length≤_
      have len := JetProduct.mulLength (stage false xs i) xs
      rw [Nat.mul_succ]; omega
  | true =>
    induction i with
    | zero => simp [stage,RationalJet.inverse]
    | succ i ih =>
      change (JetUnits.unit false (RationalJet.mul (JetUnits.unit true xs) (stage true xs i))).length≤_
      rw [JetUnits.size,Nat.mul_succ]
      have len := JetProduct.mulLength (JetUnits.unit true xs) (stage true xs i)
      rw [JetUnits.size] at len; omega

theorem correct (alg : JetProduct.Sound) (add : JetUnits.Sound) (inv : Bool) (xs : List ℚ) (steps : ℕ) :
    eval inv (array xs) steps=array (stage inv xs steps) := by
  let f := fun i=>array (stage inv xs i)
  let s : Store 2 := ![array xs,natWord steps]
  have init : array (if inv then [] else [1])=f 0 := by cases inv <;> rfl
  have nextVal (i : ℕ) (_ : i<steps) : next inv (Fin.cons (natWord i) (Fin.cons (f i) s))=f (i+1) := by
    cases inv
    · exact JetProduct.correct alg _ _
    · change JetUnits.adjust false (JetProduct.evaluate (JetUnits.adjust true (array xs)) (array (stage true xs i)))=_
      rw [JetUnits.correct,JetProduct.correct alg,JetUnits.correct]; rfl
  have bounds (i : ℕ) (hi : i≤steps) : (f i).length≤cap (array xs) steps := by
    have h := enlarge (height alg add (stored xs) i inv) (Nat.mul_le_mul_left _ hi)
    have q := tableBound h
    have deg := (degree xs i inv).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) 1)
    apply q.trans
    rw [cap,arrayLength]; unfold room
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ deg) _
  change WordFold.run (next inv) s _ steps _=f steps
  rw [init,WordFold.trace (next inv) s f steps _ nextVal bounds]

noncomputable def applyTo {n} {x : Store n→List Bool} {d : Store n→ℕ} (inv : Bool) (alu : BinaryMagnitude.Sound)
    (X : Routine x) (D : Number d) : Routine (fun s=>eval inv (x s) (d s)) :=
  (two (f:=fun s : Store 2=>eval inv (s 0) (s 1).length) (machine inv alu) X D).convert (fun s=>by simp)

end Ssc.D1.JetIteration


