-- Prove2me | Definitions.hex_d4.hex_49.Def_SscTotalResidue
-- name    : SscTotalResidue
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:10:17.222602+00:00
-- url     : https://prove2.me/theorems/d449f436-ae06-56ff-8ba8-fc6d0259ac3b
-- title:
--   Reduction of arbitrary binary rationals
-- statement:
--   Euclidean remainders and a modular Bézout column implement the residue operation at all precisions and for every denominator.

import Definitions.hex_20.hex_cd.Def_SscRationalResidueMachine
import Definitions.hex_27.hex_b3.Def_SscOrderMachine

namespace Ssc.D1.TotalResidue

open WordCode WordFunction WordRecords WordIteration BinaryMagnitude

/-- The proof tracks both Bézout columns. Only the first column is represented on tape. -/
structure State where
  a : ℕ
  b : ℕ
  oldA : ℤ
  nowA : ℤ
  oldB : ℤ
  nowB : ℤ

def move (s : State) : State :=
  if s.b=0 then s else
    ⟨s.b,s.a%s.b,s.nowA,s.oldA-(s.a/s.b:ℕ)*s.nowA,s.nowB,s.oldB-(s.a/s.b:ℕ)*s.nowB⟩
def answer (s : State) := (Nat.xgcdAux s.b s.nowA s.nowB s.a s.oldA s.oldB).2.1
def pair (s : State) := (s.a,s.b)

theorem invariant (s : State) : answer (move s)=answer s := by
  by_cases h : s.b=0
  · simp [move,h]
  · simpa only [move,if_neg h,answer,Int.natCast_ediv] using congrArg (fun z : ℕ×ℤ×ℤ=>z.2.1)
      (Nat.xgcdAux_rec (s:=s.nowA) (t:=s.nowB) (r':=s.a) (s':=s.oldA) (t':=s.oldB) (Nat.pos_of_ne_zero h)).symm

theorem remainders (s : State) : pair (move s)=BinaryGcd.move (pair s) := by
  by_cases h : s.b=0 <;> simp [move,pair,BinaryGcd.move,h]

def wire (p : ℕ) (s : State) :=
  framed (BinaryNat.write s.a) (framed (BinaryNat.write s.b)
    (framed (ResidueFunction.write p (s.oldA:ZMod (2^p))) (ResidueFunction.write p (s.nowA:ZMod (2^p)))))

def oldValue (x : List Bool) := start (rest (rest x))
def iteration (p : ℕ) (x : List Bool) :=
  let a := bitsValue (start x)
  let b := bitsValue (start (rest x))
  let last := rest (rest (rest x))
  let q := ResidueFunction.write p ((a/b:ℕ):ZMod (2^p))
  if b=0 then x else framed (start (rest x)) (framed (BinaryNat.write (a%b))
    (framed last (applyWord .sub p (oldValue x) (applyWord .mul p q last))))

variable {n : ℕ} {x : Store n→List Bool} {p : Store n→ℕ}

noncomputable def step (alu : Sound) (P : Number p) (X : Routine x) : Routine (fun s=>iteration (p s) (x s)) := by
  let a := firstWord X
  let b := firstWord (tailWords X)
  let old := firstWord (tailWords (tailWords X))
  let last := tailWords (tailWords (tailWords X))
  let q := ResidueFunction.number P (BinaryNat.div alu a b)
  let next := calculate .sub P old (calculate .mul P q last)
  let body := framedWord b (framedWord (BinaryNat.mod alu a b) (framedWord last next))
  apply (whenTrue (atMost alu b (literal [])) X body).convert
  intro s; simp [iteration,oldValue,show bitsValue []=0 from rfl]

theorem updated (alu : Sound) (p : ℕ) (s : State) : iteration p (wire p s)=wire p (move s) := by
  by_cases h : s.b=0
  · simp only [iteration,wire,(split ..).1,(split ..).2,BinaryNat.read,h,if_true,move]
  · simp only [iteration,wire,(split ..).1,(split ..).2,BinaryNat.read,oldValue,h,if_false,move,
      ResidueFunction.operation alu,WordRing.act,RingCode.residues,Int.cast_sub,Int.cast_mul,Int.cast_natCast]

theorem size (p w : ℕ) (s : State) (sm : max s.a s.b<2^w) : (wire p s).length≤4*w+3*p+3 := by
  have a := Nat.size_le.mpr ((le_max_left ..).trans_lt sm : s.a<2^w)
  have b := Nat.size_le.mpr ((le_max_right ..).trans_lt sm : s.b<2^w)
  have lens (z : ZMod (2^p)) : (ResidueFunction.write p z).length=p := by simp [ResidueFunction.write,TapeCodec.residue]
  simp only [wire,framed,List.length_append,List.length_replicate,List.length_cons,lens,BinaryNat.length]
  omega

theorem maxNext (s : State) : max (move s).a (move s).b≤max s.a s.b := by
  have eq := congrArg (fun r : ℕ×ℕ=>max r.1 r.2) (remainders s)
  exact eq.le.trans (BinaryGcd.maximum _)

theorem half (s : State) : 2*(move (move s)).b≤s.b := by
  have eq := congrArg Prod.snd ((remainders (move s)).trans (congrArg BinaryGcd.move (remainders s)))
  change 2*(pair (move (move s))).2≤(pair s).2
  rw [eq]
  exact BinaryGcd.half (pair s)

def initial (p : ℕ) (z : ZMod (2^p)) : State := ⟨2^p,z.val,0,1,1,0⟩

theorem zmodAnswer (p : ℕ) (z : ZMod (2^p)) : ((answer (initial p z):ℤ):ZMod (2^p))=z⁻¹ := by
  let n := 2^p
  change ((Nat.gcdA z.val n:ℤ):ZMod n)=z⁻¹
  have inv (n : ℕ) (gt : 0<n) (x : ZMod n) : ((Nat.gcdA x.val n:ℤ):ZMod n)=x⁻¹ := by
    cases n with
    | zero => omega
    | succ n => rfl
  exact inv _ (Nat.two_pow_pos p) z


def path (s : State) : ℕ→State
  | 0 => s
  | i+1 => move (path s i)

theorem pathBound (s : State) (i : ℕ) : max (path s i).a (path s i).b≤max s.a s.b := by
  induction i with
  | zero => rfl
  | succ i ih => exact (maxNext _).trans ih

theorem pathShift (s : State) (i : ℕ) : path s (i+1)=path (move s) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg move ih

theorem stops (d : ℕ) (s : State) (small : s.b<2^d) : (path s (2*d)).b=0 := by
  induction d generalizing s with
  | zero => simpa [path] using small
  | succ d ih =>
    rw [show 2*(d+1)=2*d+1+1 by omega,pathShift,pathShift]
    apply ih
    have bound := half s
    rw [pow_succ] at small
    omega

theorem pathAnswer (s : State) (i : ℕ) : answer (path s i)=answer s := by
  induction i with
  | zero => rfl
  | succ i ih => exact (invariant _).trans ih

noncomputable def invert (alu : Sound) (P : Number p) (X : Routine x) :
    ResidueFunction.Encoded p (fun s=>(bitsValue (x s):ZMod (2^(p s)))⁻¹) := by
  let m := OrderMachine.power alu P
  let b := BinaryNat.mod alu X m
  let zero := ResidueFunction.number P (BinaryNat.constNat 0)
  let one := ResidueFunction.number P (BinaryNat.constNat 1)
  let seed := framedWord m (framedWord b (framedWord zero one))
  let cap := plus (plus (times (constant 4) (plus P (constant 1))) (times (constant 3) P)) (constant 3)
  let f := fun s : Store (n+2)=>iteration (p (Fin.tail (Fin.tail s))) (s 1)
  let F : Routine f := step alu (lift (lift P)) (argument 1)
  let run := WordFold.routine F seed (times (constant 2) P) cap
  apply (firstWord (tailWords (tailWords run))).convert
  intro s
  let v := p s
  let z : ZMod (2^v) := bitsValue (x s)
  let a := initial v z
  let u := fun i=>wire v (path a i)
  have modulus : bitsValue (BinaryNat.write (2^v))=2^v := BinaryNat.read _
  have startEq : framed (BinaryNat.write (2^v)) (framed (BinaryNat.write (bitsValue (x s)%bitsValue (BinaryNat.write (2^v))))
      (framed (ResidueFunction.write v (0:ℕ)) (ResidueFunction.write v (1:ℕ))))=u 0 := by
    rw [modulus]
    simp [u,path,a,wire,initial,z,ZMod.val_natCast]
  have each (i : ℕ) (_ : i<2*v) : f (Fin.cons (natWord i) (Fin.cons (u i) s))=u (i+1) := updated alu _ _
  have hmod : (2:ℕ)^v<2^(v+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have bounded (i : ℕ) (_ : i≤2*v) : (u i).length≤4*(v+1)+3*v+3 :=
    size _ _ _ ((pathBound a i).trans_lt (max_lt hmod (z.val_lt.trans hmod)))
  have eq := WordFold.trace f s u (2*v) _ each bounded
  change oldValue (WordFold.run f s _ (2*v) (4*(v+1)+3*v+3))=ResidueFunction.write v z⁻¹
  rw [startEq,eq]
  have done := stops v a z.val_lt
  have old : (path a (2*v)).oldA=answer a := by
    rw [←pathAnswer a (2*v),answer,done,Nat.xgcd_zero_left]
  change oldValue (wire v (path a (2*v)))=_
  simp only [oldValue,wire,(split ..).1,(split ..).2,old,zmodAnswer,a]

noncomputable def rational {q : Store n→ℚ} (alu : Sound) (P : Number p) (Q : BinaryRat.Parts q) :
    ResidueFunction.Encoded p (fun s=>rationalResidue (p s) (q s)) := by
  let inv := (invert alu P Q.denominator).convert (fun s=>by
    change ResidueFunction.write (p s) ((bitsValue (BinaryNat.write (q s).den):ZMod (2^(p s)))⁻¹)=
      ResidueFunction.write (p s) ((q s).den:ZMod (2^(p s)))⁻¹
    rw [BinaryNat.read])
  exact ResidueFunction.alu alu .mul P (ResidueFunction.integer alu P Q.numerator) inv

end Ssc.D1.TotalResidue


