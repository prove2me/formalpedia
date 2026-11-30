-- Prove2me | Definitions.hex_ae.hex_c1.Def_GL2QFT_Circuits_ExceptionalShuffle
-- name    : GL2QFT_Circuits_ExceptionalShuffle
-- status  : Definition
-- author  : @marozols
-- created : 2026-11-30T03:54:02.686196+00:00
-- url     : https://prove2.me/theorems/aec1b7be-fecf-5cef-a84c-fb0c21268c2c
-- title:
--   Two-register reversible arithmetic shuffle for exceptional labels
-- statement:
--   Split the suffix into two equal-width low registers $a,b$, unused high bits and the rejection flag. If $f$ computes the forward label and $g$ reads its source, set $a'=b\mathbin{\oplus}f(a)$ and $b'=a\mathbin{\oplus}g(a')$. Toggle the rejection flag exactly when the original seed is valid. The formulas are invertible on arbitrary register contents.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko and Ozols, Quantum Fourier transform toolbox, arXiv:2608.28573, §6.5, exceptional correction. The cyclic-distance sampler, rank inverse, and two-register reversible exchange implement the exceptional packet on the published GL2QFT representation codes.

import Definitions.hex_4c.hex_34.Def_GL2QFT_Circuits_ExceptionalUnrank

noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms
namespace GL2QFT.Circuits.Exceptional.Offers

def laneWidth (D : FieldData) := 3*D.labW+1
abbrev Lane (D : FieldData) := Qubits (laneWidth D)
def gapWidth (D : FieldData) := suffixWidth D 0-(2*laneWidth D+1)
abbrev Lanes (D : FieldData) := Lane D × Lane D × Qubits (gapWidth D) × Bool

lemma lanes_fit (D : FieldData) : 2*laneWidth D+1 ≤ suffixWidth D 0 := by
  unfold suffixWidth laneWidth; simp only [Nat.zero_add]
  nlinarith [sq_nonneg ((D.labW:ℤ)-1)]

def splitLanes (D : FieldData) (z : Suffix D 0) : Lanes D :=
  let h := lanes_fit D
  (fun i => z ⟨i.val,by have := i.isLt; omega⟩,
   fun i => z ⟨laneWidth D+i.val,by have := i.isLt; omega⟩,
   fun i => z ⟨2*laneWidth D+i.val,by have hi := i.isLt; unfold gapWidth at hi; omega⟩,
   z (rejectionWire D 0))

def joinLanes (D : FieldData) (x : Lanes D) : Suffix D 0 := fun i =>
  if h : i.val<laneWidth D then x.1 ⟨i.val,h⟩
  else if h' : i.val<2*laneWidth D then x.2.1 ⟨i.val-laneWidth D,by omega⟩
  else if h'' : i.val<suffixWidth D 0-1 then
    x.2.2.1 ⟨i.val-2*laneWidth D,by have := lanes_fit D; unfold gapWidth; omega⟩
  else x.2.2.2

def laneEquiv (D : FieldData) : Suffix D 0 ≃ Lanes D where
  toFun := splitLanes D
  invFun := joinLanes D
  left_inv z := by
    funext i
    unfold joinLanes splitLanes
    split_ifs with h h' h''
    · rfl
    · apply congrArg z; apply Fin.ext; change laneWidth D+(i.val-laneWidth D)=i.val; omega
    · apply congrArg z; apply Fin.ext; change 2*laneWidth D+(i.val-2*laneWidth D)=i.val; omega
    · apply congrArg z; apply Fin.ext; change suffixWidth D 0-1=i.val; have := i.isLt; omega
  right_inv x := by
    have H := lanes_fit D
    rcases x with ⟨a,b,c,t⟩
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) ?_))
    · simp [splitLanes,joinLanes,i.isLt]
    · have hi := i.isLt
      simp [splitLanes,joinLanes,show ¬laneWidth D+i.val<laneWidth D by omega,
        show laneWidth D+i.val<2*laneWidth D by omega]
    · have hi := i.isLt; unfold gapWidth at hi
      simp [splitLanes,joinLanes,show ¬2*laneWidth D+i.val<laneWidth D by omega,
        show ¬2*laneWidth D+i.val<2*laneWidth D by omega,
        show 2*laneWidth D+i.val<suffixWidth D 0-1 by omega]
    · simp [splitLanes,joinLanes,rejectionWire,show ¬suffixWidth D 0-1<laneWidth D by omega,
        show ¬suffixWidth D 0-1<2*laneWidth D by omega]

def readBits (s : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | i::is => (s i).toNat+2*readBits s is

def word (D : FieldData) (a : Lane D) (k : ℕ) : ℕ :=
  readBits (fun i => if hi : i<laneWidth D then a ⟨i,hi⟩ else false)
    ((List.range D.labW).map (k*D.labW+·))

def channelOfWords (D : FieldData) (tag x : ℕ) : Channel D :=
  let j : Rank D := ⟨x%rankCount D,Nat.mod_lt _ (by unfold rankCount; positivity)⟩
  if tag=0 then .inl () else if tag=1 then .inr (.inl false)
  else if tag=4 then .inr (.inl true) else if tag=2 then .inr (.inr (.inl j))
  else .inr (.inr (.inr j))

def forward (D : FieldData) (γ : D.Lab) (b : Bool) (a : Lane D) : Option (Out D) :=
  let α := candidate D γ b
  if 2*α=γ ∧ slot D α=b ∧ a ⟨3*D.labW,by unfold laneWidth; omega⟩=false then
    unrank D γ α (channelOfWords D (word D a 0) (word D a 1)) else none

def backward (D : FieldData) (γ : D.Lab) (b : Bool) (a : Lane D) : Channel D :=
  let α := candidate D γ b
  let t := word D a 0
  let x := word D a 1
  if t=0 then .inl ()
  else if t=1 then .inr (.inl (decide (x≠α.val)))
  else if t=2 then .inr (.inr (.inl (rankOf D (D.q-1) x α.val)))
  else .inr (.inr (.inr (rankOf D (D.q+1) (x/(D.q-1)) (α.val+(slot D α).toNat))))

def laneXor {D : FieldData} (a b : Lane D) : Lane D := fun i => a i ^^ b i

/-- Two XOR updates and a register exchange give a permutation of all basis
words for arbitrary forward and backward maps. The flag toggles on a valid
source, and both updates leave the other workspace bits alone. -/
def exchange {D : FieldData} (f g : Lane D → Lane D) (ok : Lane D → Bool) : Equiv.Perm (Lanes D) where
  toFun x :=
    let a := laneXor x.2.1 (f x.1)
    (a,laneXor x.1 (g a),x.2.2.1,x.2.2.2 ^^ ok x.1)
  invFun y :=
    let a := laneXor y.2.1 (g y.1)
    (a,laneXor y.1 (f a),y.2.2.1,y.2.2.2 ^^ ok a)
  left_inv x := by
    have hx (a b : Lane D) : laneXor (laneXor a b) b=a := by funext i; simp [laneXor,Bool.xor_assoc]
    simp only [hx,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  right_inv x := by
    have hx (a b : Lane D) : laneXor (laneXor a b) b=a := by funext i; simp [laneXor,Bool.xor_assoc]
    simp only [hx,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

def shuffle (D : FieldData) (γ : D.Lab) (b : Bool) : Equiv.Perm (Suffix D 0) :=
  let out := forward D γ b
  let f := fun a => (out a).elim (fun _ => false) (fun o => (splitLanes D (physical D 0 γ o)).1)
  let g := fun a => (splitLanes D (seed D (backward D γ b a) false)).1
  (laneEquiv D).trans ((exchange f g (fun a => (out a).isSome)).trans (laneEquiv D).symm)

end GL2QFT.Circuits.Exceptional.Offers


