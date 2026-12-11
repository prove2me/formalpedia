-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.incidentForestMask_leafOrder
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T22:45:15.948879+00:00
-- url     : https://prove2.me/submissions/b129eb0d-72b1-4085-a0b1-4a0bebab5c3a

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout

open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

section

namespace AdaptiveRefresh.Main.RAMImplementation

/-- Enumerating active leaves in heap order preserves the order of dense
edge indices, including distinct edges with identical endpoints. -/
private theorem activeTreeLeaves_eq_filter_range (alive : ℕ → Bool) (depth node : ℕ) :
    activeTreeLeaves alive depth node =
      (List.range' (2^depth*node) (2^depth)).filter alive := by
  induction depth generalizing node with
  | zero =>
    by_cases h : alive node = true <;> simp [activeTreeLeaves,h]
  | succ d ih =>
    rw [activeTreeLeaves,ih,ih,← List.filter_append]
    congr 1
    rw [show 2^d*(2*node+1) = 2^d*(2*node)+2^d by ring,List.range'_append_1]
    congr 1 <;> ring

/-- A global edge index can serve directly as the offset of its leaf in
each endpoint tree. The unused suffix of a power-of-two block stays inactive. -/
private theorem activeTreeLeaves_dense (depth length : ℕ) (keep : ℕ → Bool)
    (hcap : length ≤ 2^depth) :
    let base := 2^depth
    let used := fun leaf => decide (leaf-base < length) && keep (leaf-base)
    activeTreeLeaves used depth 1 = ((List.range length).filter keep).map (base+·) := by
  dsimp only
  rw [activeTreeLeaves_eq_filter_range,Nat.mul_one,List.range'_eq_map_range,List.filter_map]
  congr 1
  rw [show 2^depth = length+(2^depth-length) by omega, List.range_add, List.filter_append]
  have hp : ∀ i ∈ List.range length, (decide (i < length) && keep i) = keep i := by
    intro i hi
    simp [List.mem_range.mp hi]
  simp only [Function.comp_def,Nat.add_sub_cancel_left]
  rw [List.filter_congr hp]
  simp [List.filter_map,Function.comp_def]

/-- Reading the edge records named by the tree gives exactly the reference
incident list in the same order, which is needed for the uniform incident draw. -/
private theorem incident_dense_leaf_order (G : Graph) (depth u : ℕ) (live : ℕ → Bool)
    (hcap : G.length ≤ 2^depth) :
    let base := 2^depth
    let edge := fun i => G.getD i ⟨0,0,0,0⟩
    let atVertex := fun i => decide ((edge i).u = u ∨ (edge i).v = u)
    let used := fun leaf => decide (leaf-base < G.length) &&
      (live (leaf-base) && atVertex (leaf-base))
    (activeTreeLeaves used depth 1).map (fun leaf => edge (leaf-base)) =
      incident (((List.range G.length).filter live).map edge) u := by
  dsimp only
  rw [activeTreeLeaves_dense depth G.length (fun i => live i && decide ((G.getD i ⟨0,0,0,0⟩).u = u ∨ (G.getD i ⟨0,0,0,0⟩).v = u)) hcap]
  simp [incident,List.filter_map,List.filter_filter,List.map_map,Function.comp_def,Bool.and_comm]

end AdaptiveRefresh.Main.RAMImplementation

end

section

namespace AdaptiveRefresh.Main.RAMImplementation

theorem _root_.solution (G : Graph) (d v : ℕ) (live : ℕ → Bool)
    (hcap : G.length ≤ 2^d) :
    let edge := fun j => G.getD j ⟨0,0,0,0⟩
    (activeTreeLeaves (incidentForestMask G d live v) d 1).map (fun l => edge (l-2^d)) =
      incident (((List.range G.length).filter live).map edge) v := by
  let edge := fun i => G.getD i ⟨0,0,0,0⟩
  let used := fun l => decide (l-2^d < G.length) && (live (l-2^d) &&
    decide ((edge (l-2^d)).u = v ∨ (edge (l-2^d)).v = v))
  have eq : activeTreeLeaves (incidentForestMask G d live v) d 1 = activeTreeLeaves used d 1 := by
    rw [activeTreeLeaves_eq_filter_range,activeTreeLeaves_eq_filter_range]
    apply List.filter_congr
    intro j hj
    have lb : 2^d ≤ j := by
      obtain ⟨i,_,he⟩ := List.mem_range'.mp hj
      simpa [he]
    simp [incidentForestMask,lb,used,edge]
  dsimp only
  rw [eq]
  exact incident_dense_leaf_order G d v live hcap

end AdaptiveRefresh.Main.RAMImplementation

end


