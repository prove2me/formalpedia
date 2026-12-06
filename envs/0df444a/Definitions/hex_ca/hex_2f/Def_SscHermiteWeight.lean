-- Prove2me | Definitions.hex_ca.hex_2f.Def_SscHermiteWeight
-- name    : SscHermiteWeight
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:14:37.122176+00:00
-- url     : https://prove2.me/theorems/ca2fcd83-3a4f-5a4d-bf88-ee76a7d4c461
-- title:
--   Normalized Hermite weight polynomial
-- statement:
--   Generate the powers of linear factors on the binary grid and bound all coefficients of each partial product.

import Definitions.hex_fd.hex_aa.Def_SscJetIteration
import Definitions.hex_3e.hex_7f.Def_SscHermiteIndices

namespace Ssc.D1.HermiteWeight

open WordCode WordFunction WordRecords JetTape JetBounds HermiteIndices

def FractionSound := ∀(N : ℕ) (x y : ℤ),x.natAbs≤N→y.natAbs≤N→
  (((x:ℚ)/(y:ℚ)).den∣N.factorial) ∧ |(x:ℚ)/(y:ℚ)|≤N

def factor (N c u h t j : ℕ) (xs : List ℚ) :=
  if j=0 ∨ j=t then xs else RationalJet.mul (JetIteration.stage false [1,slope N c t j] (degree u h j)) xs
def stages (N c u h t i : ℕ) := ((List.range N).drop (N-i)).foldr (factor N c u h t) [1]

def linearBits (N : ℕ) := (N+2)*(N+2)
def quota (N u h : ℕ) := room (1+(4*(h*u)+1)*N) ((linearBits N+2)*(h*u)*N)

theorem linearHeight (frac : FractionSound) (N c t j : ℕ) (pos : 0<N) : Envelope [1,slope N c t j] (linearBits N) := by
  have sub : (difference N c t j).natAbs≤N := Int.natAbs_coe_sub_coe_le_of_le (Nat.mod_lt _ pos).le (Nat.mod_lt _ pos).le
  have both := frac N N (difference N c t j) (by simp) sub
  simp only [Int.cast_natCast] at both
  change (slope N c t j).den∣N.factorial ∧ |slope N c t j|≤N at both
  have pow : N^N≤(2^N)^N := Nat.pow_le_pow_left Nat.lt_two_pow_self.le N
  rw [←pow_mul] at pow
  have b : N*N≤linearBits N := by unfold linearBits; nlinarith
  have nb : N+1≤linearBits N := by unfold linearBits; nlinarith
  have hb : N+1≤2^(linearBits N) := nb.trans Nat.lt_two_pow_self.le
  refine ⟨⟨N.factorial,Nat.factorial_pos _,(Nat.factorial_le_pow N).trans (pow.trans (Nat.pow_le_pow_right (by decide) b)),?_⟩,?_⟩
  · simp [RationalJet.common,both.1]
  · simp only [RationalJet.mass,abs_one,add_zero]
    have h : (N:ℚ)+1≤(2:ℚ)^(linearBits N) := by exact_mod_cast hb
    linarith [both.2]

theorem productSize (frac : FractionSound) (alg : JetProduct.Sound) (add : JetUnits.Sound)
    (N c u h t : ℕ) (pos : 0<N) (js : List ℕ) :
    let xs := js.foldr (factor N c u h t) [1]
    Envelope xs ((linearBits N+2)*(h*u)*js.length) ∧ xs.length≤1+(4*(h*u)+1)*js.length := by
  induction js with
  | nil => exact ⟨JetIteration.unitEnvelope,by simp⟩
  | cons j js ih =>
    dsimp only [List.foldr_cons,List.length_cons]
    let m := h*u
    let s := [1,slope N c t j]
    let deg := degree u h j
    have small : deg≤m := Nat.mul_le_mul_left _ (Nat.sub_le ..)
    have left := JetIteration.height alg add (linearHeight frac N c t j pos) deg false
    have w := JetIteration.degree s deg false
    change (JetIteration.stage false s deg).length≤4*deg+1 at w
    have l := JetProduct.mulLength (JetIteration.stage false s deg) (js.foldr (factor N c u h t) [1])
    by_cases skip : j=0 ∨ j=t
    · rw [factor,if_pos skip]
      refine ⟨enlarge ih.1 ?_,?_⟩
      · exact Nat.mul_le_mul_left _ (Nat.le_succ _)
      · exact ih.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_succ _)) _)
    · rw [factor,if_neg skip]
      let prod := JetProduct.productBound alg left ih.1
      refine ⟨enlarge prod ?_,?_⟩
      · rw [Nat.mul_succ,Nat.add_comm ((linearBits N+2)*deg)]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ small) _
      · rw [Nat.mul_succ]
        have len := ih.2
        change (RationalJet.mul (JetIteration.stage false s deg) (js.foldr (factor N c u h t) [1])).length≤1+((4*m+1)*js.length+(4*m+1))
        change (js.foldr (factor N c u h t) [1]).length≤1+(4*m+1)*js.length at len
        omega

def linear {n} {q : Store n→ℚ} (Q : BinaryRat.Parts q) : Routine (fun s=>array [1,q s]) :=
  framedWord (constant 2) (framedWord (literal (BinaryRat.write 1)) (framedWord Q.word (literal [])))

def rawFactor (N c u h t j : ℕ) (x : List Bool) :=
  if j=0 ∨ j=t then x else JetProduct.evaluate (JetIteration.eval false (array [1,slope N c t j]) (degree u h j)) x

variable {n : ℕ} {N c u h t j : Store n→ℕ} {x : Store n→List Bool}

noncomputable def factorWord (alu : BinaryMagnitude.Sound) (D : Number N) (C : Number c) (U : Number u) (H : Number h)
    (T : Number t) (J : Number j) (X : Routine x) : Routine (fun s=>rawFactor (N s) (c s) (u s) (h s) (t s) (j s) (x s)) := by
  let lin := linear (slopeWord alu D C T J)
  let power := JetIteration.applyTo false alu lin (degreeWord U H J)
  let prod := JetIteration.multiply alu power X
  apply (whenTrue (eqTest J (constant 0)) X (whenTrue (eqTest J T) X prod)).convert
  intro s; by_cases a : j s=0 <;> by_cases b : j s=t s <;> simp [rawFactor,a,b]

def takeStep (s : Store 7) :=
  let N := (s 2).length
  rawFactor N (s 3).length (s 4).length (s 5).length (s 6).length (N-1-(s 0).length) (s 1)

def weight (s : Store 5) := WordFold.run takeStep s (array [1]) (s 0).length (quota (s 0).length (s 2).length (s 3).length)

noncomputable def build (alu : BinaryMagnitude.Sound) : Routine weight := by
  let a := fun j : Fin 7=>size (argument j)
  let idx := GridConstruction.difference (CoefficientList.pred (a 2)) (a 0)
  let step : Routine takeStep := factorWord alu (a 2) (a 3) (a 4) (a 5) (a 6) idx (argument 1)
  let b := fun j : Fin 5=>size (argument j)
  let m := times (b 3) (b 2)
  let width := plus (constant 1) (times (plus (times (constant 4) m) (constant 1)) (b 0))
  let N := plus (b 0) (constant 2)
  let bits := times (times (plus (times N N) (constant 2)) m) (b 0)
  let cap := plus (times (plus (times (constant 14) (plus (times (constant 2) bits) (constant 1))) (constant 9)) width) (constant 1)
  exact WordFold.routine step (literal (array [1])) (b 0) cap

theorem result (frac : FractionSound) (alg : JetProduct.Sound) (add : JetUnits.Sound) (N c u h t : ℕ) (pos : 0<N) :
    weight ![natWord N,natWord c,natWord u,natWord h,natWord t]=array (stages N c u h t N) := by
  let s : Store 5 := ![natWord N,natWord c,natWord u,natWord h,natWord t]
  let f := fun i=>array (stages N c u h t i)
  have init : f 0=array [1] := by
    have nil : (List.range N).drop N=[] := List.drop_eq_nil_of_le (by simp)
    simp [f,stages,nil]
  have step (i : ℕ) (hi : i<N) : takeStep (Fin.cons (natWord i) (Fin.cons (f i) s))=f (i+1) := by
    let j := N-1-i
    have a : N-(i+1)=j := by dsimp [j]; omega
    have b : N-i=j+1 := by dsimp [j]; omega
    have need : j<(List.range N).length := by simp [j]; omega
    have key : (List.range N)[j]=j := by simp
    have recur : stages N c u h t (i+1)=factor N c u h t j (stages N c u h t i) := by
      unfold stages; rw [a,b,JetProduct.preceding (List.range N) j need,List.foldr_cons,key]
    change rawFactor (natWord N).length (natWord c).length (natWord u).length (natWord h).length (natWord t).length
      ((natWord N).length-1-(natWord i).length) (f i)=_
    simp only [lengthNat]
    change rawFactor N c u h t j (array (stages N c u h t i))=array (stages N c u h t (i+1))
    rw [recur]
    by_cases skip : j=0 ∨ j=t
    · simp [rawFactor,factor,skip]
    · simp only [rawFactor,factor,if_neg skip,JetIteration.correct alg add,JetProduct.correct alg]
  have fits (i : ℕ) (_ : i≤N) : (f i).length≤quota N u h := by
    let js := (List.range N).drop (N-i)
    have le : js.length≤N := by simp [js]
    have hq := productSize frac alg add N c u h t pos js
    let c := (linearBits N+2)*(h*u)
    have bit := enlarge hq.1 (Nat.mul_le_mul_left c le)
    have shape := hq.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) 1)
    apply (tableBound bit).trans
    unfold quota room
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ shape) _
  change WordFold.run takeStep s (array [1]) (natWord N).length (quota (natWord N).length (natWord u).length (natWord h).length)=f N
  rw [lengthNat,lengthNat,lengthNat,←init,WordFold.trace takeStep s f N _ step fits]

theorem exactGrid {a : ℕ} (c t : Grid a) (u h : ℕ) :
    stages (2^(a+1)) c.val u h t.val (2^(a+1))=RationalJet.localWeight (centeredGridRep c) u h t := by
  let N := 2^(a+1)
  change ((List.range N).drop (N-N)).foldr (factor N c.val u h t.val) [1]=_
  rw [Nat.sub_self,List.drop_zero,RationalJet.localWeight]
  have same (j : ℕ) (inGrid : j∈List.range N) (xs : List ℚ) :
      factor N c.val u h t.val j xs=(if (j:Grid a)=0 ∨ (j:Grid a)=t then xs else
        RationalJet.mul (RationalJet.ops.power [1] [1,(2:ℚ)^(a+1)/((centeredGridRep c t:ℚ)-centeredGridRep c (j:Grid a))]
          (h*(u-gridLevel (j:Grid a)))) xs) := by
    have val : (j:Grid a).val=j := ZMod.val_natCast_of_lt (List.mem_range.mp inGrid)
    have z : (j:Grid a)=0 ↔ j=0 := ⟨fun e=>by simpa only [val,ZMod.val_zero] using congrArg ZMod.val e,fun e=>ZMod.val_injective _ (by rw [val,e,ZMod.val_zero])⟩
    have e : (j:Grid a)=t ↔ j=t.val := ⟨fun e=>val.symm.trans (congrArg ZMod.val e),fun e=>ZMod.val_injective _ (val.trans e)⟩
    have slope := realSlope c t (j:Grid a); rw [val] at slope
    by_cases skip : j=0 ∨ j=t.val <;> simp [factor,JetIteration.stage,degree,gridLevel,slope,val,z,e,skip,N]
  let other := fun (j : ℕ) (xs : List ℚ)=>if (j:Grid a)=0 ∨ (j:Grid a)=t then xs else
    RationalJet.mul (RationalJet.ops.power [1] [1,(2:ℚ)^(a+1)/((centeredGridRep c t:ℚ)-centeredGridRep c (j:Grid a))]
      (h*(u-gridLevel (j:Grid a)))) xs
  have fold (ls : List ℕ) (all : ∀j∈ls,j∈List.range N) :
      ls.foldr (factor N c.val u h t.val) [1]=ls.foldr other [1] := by
    induction ls with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldr_cons,List.foldr_cons,ih (fun j hj=>all j (List.mem_cons_of_mem _ hj))]
      exact same x (all _ List.mem_cons_self) _
  exact fold _ (fun _ h=>h)

end Ssc.D1.HermiteWeight


