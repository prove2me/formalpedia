-- Prove2me | Definitions.hex_65.hex_1d.Def_SscRationalHorner
-- name    : SscRationalHorner
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:12:37.034961+00:00
-- url     : https://prove2.me/theorems/651d8445-7428-53c2-b7da-34fb6988aaf0
-- title:
--   Exact polynomial evaluation over the rationals
-- statement:
--   Evaluate a coefficient list by Horner's rule. Numerator and denominator lengths stay polynomial throughout the evaluation.

import Definitions.hex_75.hex_d2.Def_SscJetProduct

namespace Ssc.D1.RationalHorner

open WordCode WordFunction WordRecords JetTape JetBounds

def Small (q : ℚ) (w : ℕ) := q.den≤2^w ∧ |q|≤(2:ℚ)^w

theorem scalar (q : ℚ) : Small q (BinaryRat.write q).length := ⟨(denSmall q).le,weightSmall q⟩

theorem coeff {x : ℚ} {xs : List ℚ} (mem : x∈xs) : Small x (array xs).length := by
  have E := stored xs
  obtain ⟨D,pos,hd,ok⟩ := E.bounded
  exact ⟨(Nat.le_of_dvd pos (ok _ mem)).trans hd,(absoluteLe mem).trans E.norm⟩

theorem bytes {q w} (h : Small q w) : (BinaryRat.write q).length≤7*(2*w+1)+3 := by
  have env : Envelope [q] w :=
    ⟨⟨q.den,q.den_pos,h.1,by simp [RationalJet.common]⟩,by simpa [RationalJet.mass] using h.2⟩
  obtain ⟨hd,hn⟩ := elementBits env (q:=q) (by simp)
  have a := GridConstruction.intWidth q.num _ hn
  have b := Nat.size_le.mpr hd
  simp only [BinaryRat.write,framed,List.length_append,List.length_replicate,List.length_cons,BinaryNat.length]
  omega

theorem product {a b u v} (x : Small a u) (y : Small b v) : Small (a*b) (u+v) := by
  constructor
  · rw [pow_add]
    exact (Nat.le_of_dvd (Nat.mul_pos a.den_pos b.den_pos) (Rat.mul_den_dvd a b)).trans (Nat.mul_le_mul x.1 y.1)
  · rw [abs_mul,pow_add]
    exact mul_le_mul x.2 y.2 (abs_nonneg _) (by positivity)

theorem add {a b u v} (x : Small a u) (y : Small b v) : Small (a+b) (u+v+1) := by
  have d := (Rat.add_den_dvd_lcm a b).trans (Nat.lcm_dvd (dvd_mul_right a.den b.den) (dvd_mul_left b.den a.den))
  constructor
  · have k := (Nat.le_of_dvd (Nat.mul_pos a.den_pos b.den_pos) d).trans (Nat.mul_le_mul x.1 y.1)
    rw [←pow_add] at k
    exact k.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  · have l := x.2.trans (pow_le_pow_right₀ (by decide : (1:ℚ)≤2) (show u≤u+v by omega))
    have r := y.2.trans (pow_le_pow_right₀ (by decide : (1:ℚ)≤2) (show v≤u+v by omega))
    rw [pow_succ]; exact (abs_add_le _ _).trans (by linarith)

def eval (z : ℚ) (xs : List ℚ) := xs.foldr (fun q b=>q+z*b) 0

theorem poly (z : ℚ) (xs : List ℚ) : eval z xs=(RingCode.readPolynomial id xs).eval z := by
  induction xs with
  | nil => simp [eval,RingCode.readPolynomial]
  | cons a xs ih => simpa only [eval,List.foldr_cons,RingCode.readPolynomial,Polynomial.eval_add,Polynomial.eval_C,
      Polynomial.eval_mul,Polynomial.eval_X,id_eq] using congrArg (fun v=>a+z*v) ih

theorem height (z : ℚ) (xs : List ℚ) (w v : ℕ) (hz : Small z v) (hx : ∀a∈xs,Small a w) :
    Small (eval z xs) ((w+v+1)*xs.length) := by
  induction xs with
  | nil => simp [eval,Small]
  | cons a xs ih =>
    let term := add (hx a List.mem_cons_self) (product hz (ih (fun q k=>hx q (List.mem_cons_of_mem _ k))))
    convert term using 1 <;> first | rfl | (simp only [List.length_cons,Nat.mul_succ]; omega)

def next (s : Store 4) :=
  let x := s 2
  let j := length x-1-(s 0).length
  BinaryRat.write (JetTape.cell x j+BinaryRat.value (s 3)*BinaryRat.value (s 1))

def bound (x z : List Bool) := 7*(2*((x.length+z.length+1)*length x)+1)+3
def compute (x z : List Bool) := WordFold.run next (![x,z] : Store 2) (BinaryRat.write 0) (length x) (bound x z)

noncomputable def machine (alu : BinaryMagnitude.Sound) : Routine (fun s : Store 2=>compute (s 0) (s 1)) := by
  let x := argument (2:Fin 4)
  let j := GridConstruction.difference (CoefficientList.pred (size (firstWord x))) (size (argument (0:Fin 4)))
  let z := BinaryRat.parse alu (argument (3:Fin 4))
  let acc := BinaryRat.parse alu (argument (1:Fin 4))
  let step : Routine next := (BinaryRat.add alu (readCell alu x j) (BinaryRat.mul alu z acc)).word
  let a := argument (0:Fin 2)
  let b := argument (1:Fin 2)
  let d := size (firstWord a)
  let w := times (plus (plus (size a) (size b)) (constant 1)) d
  let cap := plus (times (constant 7) (plus (times (constant 2) w) (constant 1))) (constant 3)
  apply (WordFold.routine step (literal (BinaryRat.write 0)) d cap).convert
  intro s
  have eq : (![s 0,s 1]:Store 2)=s := by funext j; fin_cases j <;> rfl
  unfold compute; rw [eq]; rfl

theorem correct (xs : List ℚ) (z : ℚ) : compute (array xs) (BinaryRat.write z)=BinaryRat.write (eval z xs) := by
  let s : Store 2 := ![array xs,BinaryRat.write z]
  let tail := fun i=>xs.drop (xs.length-i)
  let u := fun i=>BinaryRat.write (eval z (tail i))
  have init : u 0=BinaryRat.write 0 := by simp [u,tail,eval]
  have each (i : ℕ) (hi : i<xs.length) : next (Fin.cons (natWord i) (Fin.cons (u i) s))=u (i+1) := by
    let j := xs.length-1-i
    have lo : xs.length-(i+1)=j := by dsimp [j]; omega
    have up : xs.length-i=j+1 := by dsimp [j]; omega
    have valid : j<xs.length := by dsimp [j]; omega
    have eq : tail (i+1)=xs[j]::tail i := by
      unfold tail; rw [lo,up,JetProduct.preceding xs j valid]
    change BinaryRat.write (JetTape.cell (array xs) (length (array xs)-1-(natWord i).length)+BinaryRat.value (BinaryRat.write z)*BinaryRat.value (u i))=_
    simp only [u,eq,cellAt,arrayLength,lengthNat,BinaryRat.read,eval,List.foldr_cons]
    rw [show JetTape.get xs (xs.length-1-i)=xs[j] by simp [JetTape.get,j,show xs.length-1-i<xs.length from valid]]
  have fits (i : ℕ) (_ : i≤xs.length) : (u i).length≤bound (array xs) (BinaryRat.write z) := by
    have h := bytes (height z (tail i) (array xs).length (BinaryRat.write z).length (scalar z)
      (fun a ha=>coeff (List.mem_of_mem_drop ha)))
    have le : (tail i).length≤xs.length := by simp [tail]
    have b := Nat.mul_le_mul_left ((array xs).length+(BinaryRat.write z).length+1) le
    unfold bound; rw [arrayLength]; exact h.trans (by omega)
  change WordFold.run next s _ (length (array xs)) _=_
  rw [arrayLength,←init,WordFold.trace next s u xs.length _ each fits]
  simp [u,tail]

noncomputable def read {n} {x : Store n→List Bool} {q : Store n→ℚ}
    (alu : BinaryMagnitude.Sound) (X : Routine x) (Q : BinaryRat.Parts q) :
    BinaryRat.Parts (fun s=>BinaryRat.value (compute (x s) (BinaryRat.write (q s)))) :=
  BinaryRat.parse alu (two (f:=fun s : Store 2=>compute (s 0) (s 1)) (machine alu) X Q.word)

end Ssc.D1.RationalHorner


