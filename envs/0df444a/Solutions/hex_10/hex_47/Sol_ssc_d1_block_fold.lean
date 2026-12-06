-- Prove2me | solution 1 for ssc_d1_block_fold
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:09.01104+00:00
-- url     : https://prove2.me/submissions/45d5af62-d292-44cf-96ee-4201aea3206c

import Definitions.hex_15.hex_fe.Def_SscArrayTree
import Mathlib.Algebra.BigOperators.Fin
namespace DenseFoldProof
open Ssc.D1

private theorem visit {A B : Type} (read : A → B) (emit : A → List ℕ → A) (emit' : B → List ℕ → B)
    (matchEmit : ∀ x xs, read (emit x xs)=emit' (read x) xs) (tiers : List ℕ) (budget : ℕ) (prior : List ℕ) (acc : A) :
    read (visitExponents emit tiers budget prior acc)=visitExponents emit' tiers budget prior (read acc) := by
  induction tiers generalizing budget prior acc with
  | nil => exact matchEmit _ _
  | cons j js ih =>
    simp only [visitExponents]
    exact (List.foldl_hom read (fun x k => (ih _ _ _).symm)).symm

private theorem power {A R : Type} [CommRing R] (ops : RingCode A) (read : A → R)
    (ok : ops.Correct read) (one two : A) (unit : read one=1) (double : read two=2) (n : ℕ) :
    read (ops.power one two n)=(2:R)^n := by
  induction n with
  | zero => simpa [RingCode.power] using unit
  | succ n ih => simp only [RingCode.power,ok.2.2.2,ih,double,pow_succ]

private theorem product {A R V : Type} [CommRing R] (ops : RingCode A) (read : A → R)
    (ok : ops.Correct read) (one : A) (unit : read one=1) (val : V → A) (xs : List V) :
    read (xs.foldr (fun g y => ops.mul (val g) y) one)=(xs.map (fun g => read (val g))).prod := by
  induction xs with
  | nil => simpa using unit
  | cons g gs ih => simp only [List.foldr_cons,List.map_cons,List.prod_cons,ok.2.2.2,ih]

end DenseFoldProof

theorem solution {X R K : Type} [CommRing R] [Fintype K] [DecidableEq K] {n a r : ℕ}
    (L : Ssc.D1.TileLayout K n a r) (ops : Ssc.D1.RingCode X) (read : X → R) (ok : ops.Correct read)
    (one two : X) (unit : read one=1) (double : read two=2) (p : ℕ)
    (child : Fin r → Ssc.D1.ModeCode (L.counts p) p → X) :
    read (L.foldBlocks ops one two p child)=L.foldChildren p (fun g β => read (child g β)) := by
  unfold Ssc.D1.TileLayout.foldBlocks Ssc.D1.TileLayout.foldChildren
  let modes := L.order p
  let β := Ssc.D1.readModeWord p modes
  let cost := fun w : Ssc.D1.ModeCode (L.counts p) p => Ssc.D1.codeWeight (fun g h z => L.tier g h z+1) w
  let step := fun (x : R) (xs : List ℕ) => x+ (2:R)^(cost (β xs))*∏ g, read (child g (β xs))
  rw [←ok.1]
  apply DenseFoldProof.visit read _ step
  intro x xs
  dsimp only [step]
  rw [ok.2.1,ok.2.2.2,DenseFoldProof.power ops read ok one two unit double,
    DenseFoldProof.product ops read ok one unit,Fin.prod_univ_def]
