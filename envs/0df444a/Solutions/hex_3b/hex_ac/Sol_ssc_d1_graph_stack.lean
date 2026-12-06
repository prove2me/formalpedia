-- Prove2me | solution 1 for ssc_d1_graph_stack
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:19:26.806164+00:00
-- url     : https://prove2.me/submissions/348d11d1-ada1-444e-89c9-9cf9f7020883

import Definitions.hex_b9.hex_2b.Def_SscVertexRecords
import Theorems.hex_22.hex_18.Thm_ssc_d1_reachable_frame
import Theorems.hex_03.hex_0a.Thm_ssc_d1_reachable_precision_budget
private theorem flatWords {α : Type} (xs : List α) (word : α→List Bool) {B : ℕ} (bound : ∀ i, (word i).length≤B) :
    (xs.flatMap word).length≤xs.length*B := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have := bound i
    omega

theorem solution {f : Polynomial ℤ} (mon : f.Monic) (d k s C : ℕ) (degree : f.natDegree=d+1)
    (low : ∀ v, Vector (ZMod (2^v)) (d+1)) (coeff : ∀ v (j : Fin (d+1)), (low v).get j=(f.coeff j.val : ZMod (2^v)))
    (root : Ssc.D1.PortNetwork (Ssc.D1.integralTower f (k+1))) (prec : ℕ)
    (valid : root.Valid (Ssc.D1.degreeLimit s)) (edges : root.edges≤C*s) (positive : 0<prec) (depth : ℕ)
    (graphs : Fin (depth+1) → Ssc.D1.PortNetwork (Ssc.D1.integralTower f (k+1))) (precision : Fin (depth+1) → ℕ)
    (active : ∀ i, Ssc.D1.FiniteCall mon d k s low root prec i.val (graphs i) (precision i)) :
    ∃ refs : ∀ i : Fin (depth+1), Fin (graphs i).left ⊕ Fin (graphs i).right → Ssc.D1.VertexRecord root.left root.right d k,
      (∀ i j args, (refs i j).value mon low root args=(graphs i).entryOf j args) ∧
      ((List.finRange (depth+1)).flatMap (fun i => (graphs i).frameBits (refs i))).length ≤
        (root.edges+1)*Ssc.D1.VertexRecord.frameBudget s C root.edges prec d k (root.left+root.right) := by
  classical
  let B := Ssc.D1.VertexRecord.frameBudget s C root.edges prec d k (root.left+root.right)
  let saved := fun i => ssc_d1_reachable_frame mon d k s C degree low coeff root prec valid edges positive (active i)
  let refs := fun i => (saved i).choose
  have correct (i) := (saved i).choose_spec.1
  have sizes (i) : ((graphs i).frameBits (refs i)).length≤B := (saved i).choose_spec.2
  have length := flatWords (List.finRange (depth+1)) (fun i=>(graphs i).frameBits (refs i)) sizes
  simp only [List.length_finRange] at length
  have top := (ssc_d1_reachable_precision_budget mon d k s low root prec (active (Fin.last depth))).1
  change depth+(graphs (Fin.last depth)).edges≤root.edges at top
  refine ⟨refs,correct,length.trans (Nat.mul_le_mul_right B (by omega))⟩
