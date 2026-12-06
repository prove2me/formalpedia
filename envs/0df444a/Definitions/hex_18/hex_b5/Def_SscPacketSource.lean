-- Prove2me | Definitions.hex_18.hex_b5.Def_SscPacketSource
-- name    : SscPacketSource
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:13:40.490352+00:00
-- url     : https://prove2.me/theorems/18b5f765-be4e-5744-9f4d-1f294c624947
-- title:
--   Packet source moments
-- statement:
--   Compute the source coefficient on a designated tile by bounded binary powering, including zero outside the tile.

import Definitions.hex_34.hex_41.Def_SscCrossingMachine
import Definitions.hex_c9.hex_18.Def_SscLayoutView
import Definitions.hex_79.hex_68.Def_SscTiles

namespace Ssc.D1.PacketSource

open WordCode WordFunction

theorem sizeBound (v i : ℕ) : (v ^ i).size ≤ i * v.size + 1 := by
  apply Nat.size_le.mpr
  have bound := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_size_self v)) i
  rw [←pow_mul,Nat.mul_comm v.size i] at bound
  exact bound.trans_lt (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self _))

noncomputable def naturalPower {n : ℕ} {v i : Store n→ℕ} (sound : BinaryMagnitude.Sound)
    (V : BinaryNat.Realizes v) (I : Number i) : BinaryNat.Realizes (fun s=>v s^i s) := by
  let next (t : Store (n+2)) := BinaryNat.write (bitsValue (t 1)*v (Fin.tail (Fin.tail t)))
  let F : Routine next := (BinaryNat.mul sound (argument (1:Fin (n+2))) (lift (lift V))).convert (fun s=>by simp [next])
  let cap := plus (times I (size V)) (constant 1)
  apply (WordFold.routine F (BinaryNat.constNat 1) I cap).convert
  intro s
  let u := fun j=>BinaryNat.write (v s^j)
  have init : BinaryNat.write 1=u 0 := by simp [u]
  rw [init]
  apply WordFold.trace next s u
  · intro j _; simp [next,u,pow_succ]
  · intro j hj
    simp only [u,BinaryNat.length]
    exact (sizeBound _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hj) _)

def tileMatch (raw : List Bool) (span key slot e : ℕ) :=
  decide (LayoutView.keyAt raw e=key ∧ LayoutView.slotAt raw e%span=slot)

def value (w : List Bool) (p ell : ℕ) (raw : List Bool) (span key slot tier e : ℕ) :=
  if tileMatch raw span key slot e then CrossingMachine.embedded w p ell ((LayoutView.slotAt raw e/span)^tier : ℕ)
  else WordChunk.padded (GridSample.blockSize w p ell) []

variable {n : ℕ} {w x : Store n→List Bool} {p ell span key slot tier e : Store n→ℕ}

noncomputable def routine (sound : BinaryMagnitude.Sound) (W : Routine w) (P : Number p) (E : Number ell)
    (X : Routine x) (D : Number span) (K : Number key) (T : Number slot) (B : Number tier) (J : Number e) :
    Routine (fun s=>value (w s) (p s) (ell s) (x s) (span s) (key s) (slot s) (tier s) (e s)) := by
  let loc := LayoutView.slot X J
  let same := eqTest (LayoutView.key X J) K
  let cell := eqTest (remainder loc D) T
  let base := BinaryNat.fromNumber sound (quotient loc D)
  let val := CrossingMachine.intWord sound W P E (BinaryInt.ofNat (naturalPower sound base B))
  let zero := BinaryMagnitude.pad (literal []) (times E (times (size W) P))
  apply (whenTrue same (whenTrue cell val zero) zero).convert
  intro s
  simp only [value,tileMatch,CrossingMachine.embedded,decide_eq_true_eq,ite_and]

end Ssc.D1.PacketSource


