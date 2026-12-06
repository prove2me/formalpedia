-- Prove2me | Definitions.hex_26.hex_83.Def_SscGraphRows
-- name    : SscGraphRows
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:15:51.847432+00:00
-- url     : https://prove2.me/theorems/2683707f-8c8a-5738-a88e-90ae12b97319
-- title:
--   Network frames and assignments
-- statement:
--   Relate the serialized vertex stream, binary assignments and original vertex functions to a port network.

import Definitions.hex_49.hex_28.Def_SscLeafSumMachine
import Definitions.hex_a1.hex_40.Def_SscBlockOutput

namespace Ssc.D1.GraphRows

open LeafProduct LeafSumMachine

def rows {A : Type} {l r d k} (G : PortNetwork A) (refs : Fin G.left ⊕ Fin G.right→VertexRecord l r d k) : List (Row G.edges l r d k) :=
  (List.finRange G.left).map (fun i=>(G.leftPort i,refs (.inl i)))++
  (List.finRange G.right).map (fun i=>(G.rightPort i,refs (.inr i)))

@[simp] theorem length {A : Type} {l r d k} (G : PortNetwork A) (refs : Fin G.left ⊕ Fin G.right→VertexRecord l r d k) :
    (rows G refs).length=G.left+G.right := by simp [rows]

theorem frame {A : Type} {l r d k} (G : PortNetwork A) (refs : Fin G.left ⊕ Fin G.right→VertexRecord l r d k) (tail : List Bool) :
    G.frameBits refs++tail=TapeCodec.natural.write G.edges++(TapeCodec.natural.write G.left++(TapeCodec.natural.write G.right++tape (rows G refs) tail)) := by
  simp [PortNetwork.frameBits,tape,rows,List.flatMap_map,Function.comp_def,List.append_assoc]

/-- The original vertex functions, at the truncation level of the current formal graph. -/
noncomputable def root {d} (k : ℕ) (I : D1.Input) (entry : Entry I) (w : Fin (d+1)→Bool) (mon : (wordPolynomial (R:=ℤ) w).Monic) :
    PortNetwork (integralTower (wordPolynomial w) (k+1)) :=
  let f := wordPolynomial (R:=ℤ) w
  let lift := fun v bits=>freezeEntry mon (k+1) I.prec (intoTower (integralModulus f (ZMod (2^I.prec))) (k+1) (entry v bits))
  ⟨I.edges,I.left,I.right,I.leftPort,I.rightPort,fun i=>lift (.inl i),fun i=>lift (.inr i)⟩

theorem rootEq {d k} (I : D1.Input) (entry : Entry I) (w : Fin (d+1)→Bool) (mon : (wordPolynomial (R:=ℤ) w).Monic)
    (h : I.ell=k+1) : root k I entry w mon=(h ▸ rootNetwork I entry mon) := by
  cases I with
  | mk s p ell left right edges lp rp ld rd =>
    change ell=k+1 at h; subst ell; rfl

theorem entryEq {d k} (I : D1.Input) (entry : Entry I) (w : Fin (d+1)→Bool) (mon : (wordPolynomial (R:=ℤ) w).Monic)
    (tag : VertexRecord I.left I.right d k) (bits : List Bool) :
    VertexCall.value I entry w mon tag bits=tag.value mon (fun v=>RingCode.bitVector (p:=v) w) (root k I entry w mon) bits := by
  cases tag <;> rfl

def rankEquiv (n : ℕ) : Fin (2^n) ≃ (Fin n→Bool) where
  toFun i := assignment n i.val
  invFun f := ⟨bitsValue (List.ofFn f),by simpa only [List.length_ofFn] using WordCode.WordCounter.below (List.ofFn f)⟩
  left_inv i := Fin.ext ((congrArg bitsValue (assignmentWord n i.val)).trans (ChunkChoice.decode _ _ i.isLt))
  right_inv f := by
    have h := ChunkChoice.reencode (List.ofFn f)
    rw [List.length_ofFn,←assignmentWord] at h
    exact List.ofFn_injective h

theorem modCoeff {d} (w : Fin (d+1)→Bool) (p : ℕ)
    (coeff : ∀ j : ℕ,(wordPolynomial (R:=ℤ) w).coeff j=monicDigit w j) (i : Fin (d+1)) :
    (RingCode.bitVector (p:=p) w).get i=((wordPolynomial (R:=ℤ) w).coeff i.val : ZMod (2^p)) := by
  rw [coeff]
  change (Vector.ofFn (fun j=>if w j then 1 else 0))[i.val]=_
  cases h : w i <;> simp [monicDigit,i.isLt,h]

end Ssc.D1.GraphRows


