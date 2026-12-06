-- Prove2me | solution 1 for ssc_d1_ordered_child
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:53.891051+00:00
-- url     : https://prove2.me/submissions/e39a102d-07c9-48a0-b8c6-48e1e8f1365f

import Definitions.hex_bf.hex_07.Def_SscOrderedChild
import Theorems.hex_5f.hex_8a.Thm_ssc_d1_lifted_child

open Ssc.D1

/-- Constructing a child with explicit vertex indices preserves all contraction,
degree and edge bounds used in the recursive proof. -/
theorem solution {K A R : Type} [Fintype K] [DecidableEq K] [CommRing A] [CommRing R] {a r p}
    (G : PortNetwork A) (L : TileLayout K G.edges a r) (keys : NetworkOrder.Numbered K) (inj : Function.Injective L.place)
    (reduce : A→+* R) (freeze : R→A) (rt : Function.RightInverse freeze reduce)
    (W : Fin G.edges→Fin G.edges→R) (Q : Fin G.edges→L.Addresses→ℕ→R)
    (lv : Fin G.left→Fin r) (rv : Fin G.right→Fin r) (lr : ∀v,∀e∈G.leftPort v,L.rowSide e=lv v)
    (rr : ∀v,∀e∈G.rightPort v,L.colSide e=rv v) (g : Fin r) (β : ModeCode (L.counts p) p) (Δ : ℕ)
    (valid : G.Valid Δ) (packetDegree : 2*2^a≤Δ) :
    let H := TileLayout.orderedChild G L keys freeze W Q lv rv lr rr g β
    H.Valid Δ ∧ H.edges=L.edgeCount g ∧ H.left+H.right≤G.left+G.right+Fintype.card K ∧
      reduce H.value=L.childContraction W Q lv rv G.leftPort G.rightPort lr rr
        (reduceEntry reduce G.leftEntry) (reduceEntry reduce G.rightEntry) g β := by
  classical
  let V := TileLayout.OldVertices lv rv g
  let ord := NetworkOrder.retained lv rv g
  let A₀ := TileLayout.liftedChild G L freeze W Q lv rv lr rr g β
  let left := ord.decode.trans (Fintype.equivFin V)
  let right := keys.decode.trans (Fintype.equivFin K)
  have basic := ssc_d1_lifted_child G L inj reduce freeze rt W Q lv rv lr rr g β Δ valid packetDegree
  dsimp only
  rw [TileLayout.orderedReindex]
  refine ⟨A₀.validReorder left right basic.1,basic.2.1,?_,?_⟩
  · have l : ord.size=A₀.left := by
      change ord.size=Fintype.card V
      simpa only [Fintype.card_fin] using Fintype.card_congr ord.decode
    have r : keys.size=A₀.right := by
      change keys.size=Fintype.card K
      simpa only [Fintype.card_fin] using Fintype.card_congr keys.decode
    change ord.size+keys.size≤_
    rw [l,r]; exact basic.2.2.1
  · exact (congrArg reduce (A₀.valueReorder left right)).trans basic.2.2.2
