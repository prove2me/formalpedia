-- Prove2me | Definitions.hex_2d.hex_45.Def_SscNewtonVector
-- name    : SscNewtonVector
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:54.96336+00:00
-- url     : https://prove2.me/theorems/2d4586a3-e711-57da-924c-d2f46404b79e
-- title:
--   Newton reconstruction on coefficient vectors
-- statement:
--   A vector step transforms the coefficients of a polynomial into those of the affine Newton update.

import Definitions.hex_de.hex_1b.Def_SscHornerWords
import Definitions.hex_7a.hex_8d.Def_SscNewtonTable

namespace Ssc.D1.NewtonTable

open Pointwise HornerWords

def coeff {A} (z : A) (xs : List A) (i : ℕ) := xs[i]?.getD z

def dense {A} (z : A) (n : ℕ) (xs : List A) : Vector A n := Vector.ofFn (fun i=>coeff z xs i.val)

def update {A d} (ops : RingCode A) (t a : A) (v : Vector A (d+1)) :=
  arrayOp ops.sub (shifted a v) (arrayOp ops.mul (Vector.replicate _ t) v)

theorem lengthAdd {A} (ops : RingCode A) (xs ys : List A) :
    (ops.addCoefficients xs ys).length=max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [RingCode.addCoefficients]
  | cons x xs ih =>
    cases ys with
    | nil => simp [RingCode.addCoefficients]
    | cons y ys => simp [RingCode.addCoefficients,ih]

theorem lengthStep {A} (ops : RingCode A) (a t : A) (q : List A) :
    (ops.newtonStep a t q).length=q.length+1 := by simp [RingCode.newtonStep,lengthAdd]

theorem lengthRebuilt {A B} (ops : RingCode B) (embed : A→B) (qs : List (A×B)) :
    (rebuild ops embed qs).length=qs.length := by
  have add (xs : List (A×B)) (q : List B) : (xs.foldl (fun y x=>ops.newtonStep x.2 (embed x.1) y) q).length=q.length+xs.length := by
    induction xs generalizing q with
    | nil => simp
    | cons a xs ih => rw [List.foldl_cons,ih,lengthStep]; simp; omega
  simpa [rebuild] using add qs []

theorem readAdd {A R} [CommRing R] (ops : RingCode A) (read : A→R) (ok : ops.Correct read) (q r : List A) (i : ℕ) :
    read (coeff ops.zero (ops.addCoefficients q r) i)=read (coeff ops.zero q i)+read (coeff ops.zero r i) := by
  induction q generalizing r i with
  | nil => simp [RingCode.addCoefficients,coeff,ok.1]
  | cons a q ih =>
    cases r with
    | nil => simp [RingCode.addCoefficients,coeff,ok.1]
    | cons b r =>
      cases i with
      | zero => simp [RingCode.addCoefficients,coeff,ok.2.1]
      | succ i => simpa [RingCode.addCoefficients,coeff] using ih r i

theorem readCorrection {A R} [CommRing R] (ops : RingCode A) (read : A→R) (ok : ops.Correct read) (t : A) (q : List A) (i : ℕ) :
    read (coeff ops.zero (q.map (fun c=>ops.sub ops.zero (ops.mul t c))) i) =
      -(read t*read (coeff ops.zero q i)) := by
  simp only [coeff,List.getElem?_map]
  cases h : q[i]? <;> simp [ok.1,ok.2.2.1,ok.2.2.2]

theorem updated {A R d} [CommRing R] (ops : RingCode A) (read : A→R) (ok : ops.Correct read)
    (inj : Function.Injective read) (a t : A) (q : List A) :
    update ops t a (dense ops.zero (d+1) q)=dense ops.zero (d+1) (ops.newtonStep a t q) := by
  apply Vector.ext
  intro n hn
  let i : Fin (d+1) := ⟨n,hn⟩
  change (update ops t a (dense ops.zero (d+1) q)).get i=(dense ops.zero (d+1) (ops.newtonStep a t q)).get i
  apply inj
  simp only [update,arrayOp,shifted,dense,ofFnGet,replicateGet,ok.2.2.1,ok.2.2.2,RingCode.newtonStep,readAdd _ _ ok,readCorrection _ _ ok]
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [coeff,sub_eq_add_neg]
  · simp [coeff,sub_eq_add_neg]

theorem emptyDense {A n} (z : A) : dense z n []=Vector.replicate n z := by
  apply Vector.ext; intro i hi
  change (dense z n []).get ⟨i,hi⟩=(Vector.replicate n z).get ⟨i,hi⟩
  simp [dense,ofFnGet,replicateGet,coeff]

theorem denseOutput {A n} (z : A) (enc : A→List Bool) (xs : List A) (h : xs.length=n) :
    words enc (dense z n xs)=xs.flatMap enc := by
  have eq : (dense z n xs).toList=xs := by
    apply List.ext_getElem
    · simpa using h.symm
    · intro i ha hb
      simp [dense,coeff,List.getElem?_eq_getElem hb]
  simp [words,eq]

end Ssc.D1.NewtonTable


