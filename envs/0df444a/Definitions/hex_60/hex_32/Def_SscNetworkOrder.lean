-- Prove2me | Definitions.hex_60.hex_32.Def_SscNetworkOrder
-- name    : SscNetworkOrder
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:20.491726+00:00
-- url     : https://prove2.me/theorems/60320756-abf7-54e4-a72f-ea23f7e0d26d
-- title:
--   Explicit finite numberings for graph data
-- statement:
--   Number original vertices, packet keys, tile addresses and mode fibers using products, tuples and ordered filters of finite indices.

import Definitions.hex_08.hex_9d.Def_SscRecursiveNetwork
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Sort

namespace Ssc.D1.NetworkOrder

/-- Explicit finite numbering, including the decoding order used in a graph frame. -/
structure Numbered (α : Type) where
  size : ℕ
  decode : Fin size ≃ α

def fin (n : ℕ) : Numbered (Fin n) := ⟨n,Equiv.refl _⟩

def Numbered.pair {α β} (a : Numbered α) (b : Numbered β) : Numbered (α×β) :=
  ⟨a.size*b.size,finProdFinEquiv.symm.trans (a.decode.prodCongr b.decode)⟩

def Numbered.either {α β} (a : Numbered α) (b : Numbered β) : Numbered (α⊕β) :=
  ⟨a.size+b.size,finSumFinEquiv.symm.trans (a.decode.sumCongr b.decode)⟩

def Numbered.words {α} (a : Numbered α) (n : ℕ) : Numbered (Fin n→α) :=
  ⟨a.size^n,finFunctionFinEquiv.symm.trans (Equiv.arrowCongr (Equiv.refl _) a.decode)⟩

def keys (copies a r : ℕ) : Numbered (Fin copies×Labels a r) :=
  (fin copies).pair (((fin r).pair (fin r)).words a)

def Numbered.normalized {α} [Fintype α] (a : Numbered α) : Fin (Fintype.card α) ≃ α :=
  (finCongr (by simpa using (Fintype.card_congr a.decode).symm : Fintype.card α=a.size)).trans a.decode

/-- Filter indices in their original numerical order and transport the resulting list
of indices back to the underlying objects. -/
def Numbered.whereTrue {α} (a : Numbered α) (p : α→Prop) [DecidablePred p] : Numbered {x // p x} := by
  let F : Finset (Fin a.size) := Finset.univ.filter (fun i=>p (a.decode i))
  let e : {i : Fin a.size // i∈F} ≃ {x // p x} := {
    toFun i := ⟨a.decode i.val,(Finset.mem_filter.mp i.property).2⟩
    invFun x := ⟨a.decode.symm x.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using x.property⟩⟩
    left_inv i := Subtype.ext (a.decode.symm_apply_apply _)
    right_inv x := Subtype.ext (a.decode.apply_symm_apply _) }
  exact ⟨F.card,(F.orderIsoOfFin rfl).toEquiv.trans e⟩

def retained {l r h} (left : Fin l→Fin r) (right : Fin h→Fin r) (g : Fin r) : Numbered (TileLayout.OldVertices left right g) :=
  ((fin l).whereTrue (fun i=>left i=g)).either ((fin h).whereTrue (fun i=>right i=g))

def tiles {K} (keys : Numbered K) (i p : ℕ) : Numbered (Tile K i×Fin p) :=
  (keys.pair (fin (2^(i+1)))).pair (fin p)

def fiber {Z} (keys : Numbered Z) {r} (ends : Z→Fin r×Fin r) (g h : Fin r) : Numbered (ModeFiber ends g h) :=
  (keys.whereTrue (fun z=>(ends z).1=g)).whereTrue (fun z=>(ends z.val).2=h)

def incoming {Z} [Fintype Z] (keys : Numbered Z) {r} (ends : Z→Fin r×Fin r) (g : Fin r) :
    Incoming (modeCounts ends) g ≃ TargetFiber ends g :=
  (Equiv.sigmaCongrRight (fun h=>(fiber keys ends g h).normalized)).trans
    (Equiv.sigmaFiberEquiv (fun z : TargetFiber ends g=>(ends z.val).2))

def address {Z} [Fintype Z] (keys : Numbered Z) {r} (ends : Z→Fin r×Fin r) :
    (Σ g,Incoming (modeCounts ends) g) ≃ Z :=
  (Equiv.sigmaCongrRight (incoming keys ends)).trans (Equiv.sigmaFiberEquiv (fun z=>(ends z).1))

def order {Z} [Fintype Z] (keys : Numbered Z) {r} (ends : Z→Fin r×Fin r) :
    Fin (Fintype.card Z) ≃ Σ g,Incoming (modeCounts ends) g := keys.normalized.trans (address keys ends).symm

end Ssc.D1.NetworkOrder


