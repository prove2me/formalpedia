-- Prove2me | Definitions.hex_30.hex_40.Def_SscRecordArity
-- name    : SscRecordArity
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:16:14.85495+00:00
-- url     : https://prove2.me/theorems/3040cad0-de0f-54ab-94fc-283277d16303
-- title:
--   Arity of retained and packet vertices
-- statement:
--   Track original port arities, packet creation precision, mode widths and row counts through recursive calls.

import Definitions.hex_26.hex_83.Def_SscGraphRows

namespace Ssc.D1

def PortNetwork.arity {A : Type} (G : PortNetwork A) : Fin G.left ⊕ Fin G.right→ℕ :=
  Sum.elim (fun i=>(G.leftPort i).length) (fun i=>(G.rightPort i).length)

def VertexRecord.ValidAt {l r d k} (base : Fin l ⊕ Fin r→ℕ) (s budget arity : ℕ) : VertexRecord l r d k→Prop
  | .left i => arity=base (.inl i)
  | .right i => arity=base (.inr i)
  | .packet p m T => 0<p ∧ T.rows.length^1000≤s ∧ m≤s*budget

theorem VertexRecord.validArity {n d k s B ar : ℕ} (I : Input) (entry : Entry I) (w : Fin (d+1)→Bool) (mon : (wordPolynomial (R:=ℤ) w).Monic)
    (r : LeafProduct.Row n I.left I.right d k) (h : r.2.ValidAt (GraphRows.root k I entry w mon).arity s B ar) :
    VertexCall.WellFormed I ar r.2 := by
  obtain ⟨ps,z⟩ := r; cases z with
  | left i => exact h
  | right i => exact h
  | packet p m T => exact h.1

end Ssc.D1


