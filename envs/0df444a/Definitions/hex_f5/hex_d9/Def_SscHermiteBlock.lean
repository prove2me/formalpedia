-- Prove2me | Definitions.hex_f5.hex_d9.Def_SscHermiteBlock
-- name    : SscHermiteBlock
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:16:37.736129+00:00
-- url     : https://prove2.me/theorems/f5d9c169-8646-52d6-acad-a5723d1b2964
-- title:
--   Recover all parent coordinates from packed jets
-- statement:
--   Use the packed row at its original precision for every coordinate and assemble the complete parent block.

import Definitions.hex_e3.hex_aa.Def_SscJetCoordinateTape

namespace Ssc.D1.HermiteBlock

open WordCode WordFunction WordRecords JetCoordinateTape

def cache {a d k : ℕ} {v : Grid a→ℕ} (jets : ∀t : Grid a,List (SampleBlock d k (v t))) :=
  CoefficientList.emit (2^(a+1)) (fun (j : ℕ)=>rowRecord (jets (j:Grid a)))

def projection (N u h e l j i : ℕ) (rows : List Bool) :=
  CoefficientList.emit N (fun t=>coefficients e l j i (HermiteIndices.degree u h t) (CoefficientList.field rows t))

def cellWord (N c u h p e l j i : ℕ) (rows : List Bool) :=
  ResidueFunction.write p (rationalResidue p (HermiteCoordinate.total N c u h (projection N u h e l j i rows)))

def block (N c u h p e l : ℕ) (rows : List Bool) := (List.range l).flatMap (fun j=>
  (List.range e).flatMap (fun i=>cellWord N c u h p e l j i rows))

variable {n : ℕ} {N c u h p e l j i : Store n→ℕ} {x : Store n→List Bool}

noncomputable def project (D : Number N) (U : Number u) (H : Number h) (E : Number e) (L : Number l)
    (J : Number j) (I : Number i) (X : Routine x) : Routine (fun s=>projection (N s) (u s) (h s) (e s) (l s) (j s) (i s) (x s)) := by
  let t := size (argument (0:Fin (n+1)))
  let bytes := coefficientWord (lift E) (lift L) (lift J) (lift I) (HermiteIndices.degreeWord (lift U) (lift H) t) (selectWord (tailWords (lift X)) t)
  apply (emit bytes D).convert; intro s
  simp only [projection,CoefficientList.field,PackingPair.index,Fin.tail_cons,Fin.cons_zero,lengthNat]

noncomputable def select (alu : BinaryMagnitude.Sound) (D : Number N) (C : Number c) (U : Number u) (H : Number h)
    (P : Number p) (E : Number e) (L : Number l) (J : Number j) (I : Number i) (X : Routine x) :
    Routine (fun s=>cellWord (N s) (c s) (u s) (h s) (p s) (e s) (l s) (j s) (i s) (x s)) :=
  HermiteCoordinate.routine alu D C U H P (project D U H E L J I X)

noncomputable def routine (alu : BinaryMagnitude.Sound) (D : Number N) (C : Number c) (U : Number u) (H : Number h)
    (P : Number p) (E : Number e) (L : Number l) (X : Routine x) :
    Routine (fun s=>block (N s) (c s) (u s) (h s) (p s) (e s) (l s) (x s)) := by
  let j := size (argument (0:Fin (n+1)))
  let i := size (argument (0:Fin (n+2)))
  let elem := select alu (lift (lift D)) (lift (lift C)) (lift (lift U)) (lift (lift H)) (lift (lift P))
    (lift (lift E)) (lift (lift L)) (lift j) i (lift (lift X))
  apply (tabulate (tabulate elem (lift E)) L).convert; intro s
  simp only [Fin.tail_cons,Fin.cons_zero,lengthNat,block]

theorem dataAt {a d k : ℕ} (u h : ℕ) {v : Grid a→ℕ} (jets : ∀t : Grid a,List (SampleBlock d k (v t)))
    (t : Grid a) (j : Fin (k+1)) (i : Fin (d+1)) (b : ℕ) (inside : b<HermiteIndices.degree u h t.val) :
    bitsValue (CoefficientList.field (CoefficientList.field (projection (2^(a+1)) u h (d+1) (k+1) j.val i.val (cache jets)) t.val) b)=
      (coord (jets t) j i b).val := by
  have castEq := congrArg (fun z : Grid a=>rowRecord (jets z)) (ZMod.natCast_zmod_val t)
  rw [projection,lookupEmit _ _ _ t.val_lt,cache,lookupEmit _ _ _ t.val_lt,castEq]
  exact getCoeff _ _ _ _ _ inside

theorem assemble {A : Type} {n : ℕ} (enc : A→List Bool) (f : Fin n→A) (g : ℕ→List Bool)
    (same : ∀i : Fin n,g i.val=enc (f i)) :
    (List.range n).flatMap g=Pointwise.words enc (Vector.ofFn f) := by
  rw [HornerWords.ofFnWords,List.ofFn_eq_map,show List.range n=(List.finRange n).map Fin.val by simp,
    List.flatMap_map,List.flatMap_map]
  exact List.flatMap_congr (fun j _=>same j)

theorem correct {a d k : ℕ} (frac : HermiteWeight.FractionSound) (alg : JetProduct.Sound) (add : JetUnits.Sound)
    (origin : HermiteTerm.AtOrigin) (c : Grid a) (u M p : ℕ)
    (jets : ∀t : Grid a,List (SampleBlock d k (nodePrecision u M p t))) :
    block (2^(a+1)) c.val u ((3*M+u-1)/u) p (d+1) (k+1) (cache jets)=
      (TapeCodec.block d k p).write (Vector.ofFn (fun j=>Vector.ofFn (fun i=>RationalJet.recover u M p
        (centeredGridRep c) (fun t b=>coord (jets t) j i b)))) := by
  let h := (3*M+u-1)/u
  let enc := (TapeCodec.residue p).write
  let val := fun (j : Fin (k+1)) (i : Fin (d+1))=>RationalJet.recover u M p (centeredGridRep c) (fun t b=>coord (jets t) j i b)
  apply assemble (Pointwise.words (n:=d+1) enc) (fun j=>Vector.ofFn (val j))
  intro j
  apply assemble enc (val j)
  intro i
  exact congrArg (ResidueFunction.write p) (HermiteCoordinate.correct frac alg add origin c u M p _ _
    (fun t b hb=>dataAt u h jets t j i b hb))

end Ssc.D1.HermiteBlock


