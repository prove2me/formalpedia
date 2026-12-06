-- Prove2me | solution 1 for ssc_d1_reachable_frame
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:18:43.138592+00:00
-- url     : https://prove2.me/submissions/33b5d7b0-594b-4828-be0e-14287d85eb3d

import Definitions.hex_b9.hex_2b.Def_SscVertexRecords
import Theorems.hex_d4.hex_b8.Thm_ssc_d1_reachable_vertex_records
import Theorems.hex_b3.hex_88.Thm_ssc_d1_recorded_graph_size
import Theorems.hex_46.hex_e3.Thm_ssc_d1_finite_calls
import Theorems.hex_03.hex_0a.Thm_ssc_d1_reachable_precision_budget


theorem solution {f : Polynomial ℤ} (mon : f.Monic) (d k s C : ℕ) (degree : f.natDegree=d+1)
    (low : ∀ v, Vector (ZMod (2^v)) (d+1)) (coeff : ∀ v (j : Fin (d+1)), (low v).get j=(f.coeff j.val : ZMod (2^v)))
    (root : Ssc.D1.PortNetwork (Ssc.D1.integralTower f (k+1))) (prec : ℕ)
    (valid : root.Valid (Ssc.D1.degreeLimit s)) (edges : root.edges≤C*s) (positive : 0<prec)
    {depth G p} (call : Ssc.D1.FiniteCall mon d k s low root prec depth G p) :
    ∃ refs : Fin G.left ⊕ Fin G.right → Ssc.D1.VertexRecord root.left root.right d k,
      (∀ i args, (refs i).value mon low root args=G.entryOf i args) ∧
      (G.frameBits refs).length≤Ssc.D1.VertexRecord.frameBudget s C root.edges prec d k (root.left+root.right) := by
  classical
  let B := Ssc.D1.VertexRecord.bitBudget s root.edges prec d k (root.left+root.right)
  let bound := ssc_d1_reachable_vertex_records mon d k s degree low coeff root prec call
  let refs := fun i => (bound i).choose
  have size (i) : (refs i).write.length≤B := (bound i).choose_spec.1
  have exactness (i) := (bound i).choose_spec.2
  refine ⟨refs,exactness,?_⟩
  obtain ⟨current,_,_,num⟩ := ssc_d1_finite_calls mon d k s C prec degree low root valid edges positive call
  have height := (ssc_d1_reachable_precision_budget mon d k s low root prec call).1
  have ed : G.edges≤root.edges := by omega
  have dep : depth≤root.edges := by omega
  let V := root.left+root.right+3*(C*s)*root.edges
  have verts : G.left+G.right≤V := num.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ dep) _)
  apply (ssc_d1_recorded_graph_size G current refs size).trans
  change G.edges+(G.left+G.right)+3+(G.left+G.right)*(B+1)+2*G.edges*(G.edges+1)≤root.edges+V+3+V*(B+1)+2*root.edges*(root.edges+1)
  gcongr
