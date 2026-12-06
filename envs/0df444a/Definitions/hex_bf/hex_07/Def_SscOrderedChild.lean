-- Prove2me | Definitions.hex_bf.hex_07.Def_SscOrderedChild
-- name    : SscOrderedChild
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:36.476869+00:00
-- url     : https://prove2.me/theorems/bf07bed0-e149-5782-abf0-cd742272578f
-- title:
--   Reindexing the child network
-- statement:
--   Build the child with explicitly numbered vertex lists and prove invariance of contraction and graph validity under permutation.

import Definitions.hex_60.hex_32.Def_SscNetworkOrder

namespace Ssc.D1

def PortNetwork.reorder {A : Type} {l r} (G : PortNetwork A) (left : Fin l ≃ Fin G.left) (right : Fin r ≃ Fin G.right) : PortNetwork A :=
  ⟨G.edges,l,r,G.leftPort ∘ left,G.rightPort ∘ right,G.leftEntry ∘ left,G.rightEntry ∘ right⟩

theorem PortNetwork.valueReorder {R : Type} [CommRing R] {l r} (G : PortNetwork R)
    (left : Fin l ≃ Fin G.left) (right : Fin r ≃ Fin G.right) : (G.reorder left right).value=G.value := by
  unfold PortNetwork.value
  apply Finset.sum_congr rfl
  intro x _
  exact congrArg₂ (fun a b : R=>a*b)
    (left.prod_comp (fun i=>G.leftEntry i ((G.leftPort i).map x)))
    (right.prod_comp (fun i=>G.rightEntry i ((G.rightPort i).map x)))

private theorem reorderPerm {n m} {α : Type} (e : Fin n≃Fin m) (f : Fin m→List α) :
    ((List.finRange n).flatMap (f ∘ e)).Perm ((List.finRange m).flatMap f) := by
  have h : ((List.finRange n).map e).Perm (List.finRange m) := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map e.injective) (List.nodup_finRange m)).mpr
    intro j; exact iff_of_true (List.mem_map.mpr ⟨e.symm j,List.mem_finRange _,e.apply_symm_apply _⟩) (List.mem_finRange _)
  have lifted : (((List.finRange n).map e).flatMap f).Perm ((List.finRange m).flatMap f) := h.flatMap (fun _ _=>List.Perm.refl _)
  simpa only [List.flatMap_map,Function.comp_def] using lifted

theorem PortNetwork.validReorder {A : Type} {l r Δ} (G : PortNetwork A) (left : Fin l≃Fin G.left)
    (right : Fin r≃Fin G.right) (valid : G.Valid Δ) : (G.reorder left right).Valid Δ :=
  ⟨(reorderPerm left G.leftPort).trans valid.1,(reorderPerm right G.rightPort).trans valid.2.1,
    fun i=>valid.2.2.1 (left i),fun i=>valid.2.2.2 (right i)⟩

namespace TileLayout

variable {K R A : Type} [Fintype K] [DecidableEq K] [CommRing R] {a r p : ℕ}
    (G : PortNetwork A) (L : TileLayout K G.edges a r)

/-- The retained side is listed in original vertex order, first left and then right.
Packet vertices follow the explicit order supplied for the packet keys. -/
noncomputable def orderedChild (keys : NetworkOrder.Numbered K) (freeze : R→A) (W : Fin G.edges→Fin G.edges→R)
    (Q : Fin G.edges→L.Addresses→ℕ→R) (lv : Fin G.left→Fin r) (rv : Fin G.right→Fin r)
    (lr : ∀v,∀e∈G.leftPort v,L.rowSide e=lv v) (rr : ∀v,∀e∈G.rightPort v,L.colSide e=rv v)
    (g : Fin r) (β : ModeCode (L.counts p) p) : PortNetwork A :=
  let old := NetworkOrder.retained lv rv g
  ⟨L.edgeCount g,old.size,keys.size,
    fun i=>L.retainedPorts lv rv G.leftPort G.rightPort lr rr g (old.decode i),
    fun i=>L.packetPortList g (keys.decode i),
    fun i=>oldEntry lv rv G.leftEntry G.rightEntry g (old.decode i),
    fun i bits=>freeze (L.packetScalar W Q g β (keys.decode i) (L.packetCode g (keys.decode i) bits))⟩

theorem orderedReindex (keys : NetworkOrder.Numbered K) (freeze : R→A) (W : Fin G.edges→Fin G.edges→R)
    (Q : Fin G.edges→L.Addresses→ℕ→R) (lv : Fin G.left→Fin r) (rv : Fin G.right→Fin r)
    (lr : ∀v,∀e∈G.leftPort v,L.rowSide e=lv v) (rr : ∀v,∀e∈G.rightPort v,L.colSide e=rv v)
    (g : Fin r) (β : ModeCode (L.counts p) p) :
    orderedChild G L keys freeze W Q lv rv lr rr g β=(liftedChild G L freeze W Q lv rv lr rr g β).reorder
      ((NetworkOrder.retained lv rv g).decode.trans (Fintype.equivFin _)) (keys.decode.trans (Fintype.equivFin _)) := by
  let old := NetworkOrder.retained lv rv g
  let v := Fintype.equivFin (OldVertices lv rv g)
  let k := Fintype.equivFin K
  have one (i : Fin old.size) : old.decode i=v.symm ((old.decode.trans v) i) := (v.symm_apply_apply _).symm
  have two (i : Fin keys.size) : keys.decode i=k.symm ((keys.decode.trans k) i) := (k.symm_apply_apply _).symm
  simp [orderedChild,liftedChild,PortNetwork.reorder,Function.comp_def]
  refine ⟨funext (fun i=>congrArg (L.retainedPorts lv rv G.leftPort G.rightPort lr rr g) (one i)),
    funext (fun i=>congrArg (L.packetPortList g) (two i)),funext (fun i=>congrArg (oldEntry lv rv G.leftEntry G.rightEntry g) (one i)),?_⟩
  exact funext (fun i=>funext (fun bits=>congrArg (fun j=>freeze (L.packetScalar W Q g β j (L.packetCode g j bits))) (two i)))

end TileLayout
end Ssc.D1


