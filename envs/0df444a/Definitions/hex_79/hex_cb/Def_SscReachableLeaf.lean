-- Prove2me | Definitions.hex_79.hex_cb.Def_SscReachableLeaf
-- name    : SscReachableLeaf
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:17:05.075276+00:00
-- url     : https://prove2.me/theorems/79cb92cb-005f-568c-ada7-74868d8dc9f3
-- title:
--   Resource parameters for reachable leaves
-- statement:
--   Give uniform bounds for the two kinds of vertex evaluation and translate the physical row stream back to graph vertices.

import Definitions.hex_30.hex_40.Def_SscRecordArity
import Definitions.hex_14.hex_d7.Def_SscSchedule

namespace Ssc.D1.ReachableLeaf

noncomputable def originalWidth (A s : ℕ) := A*degreeLimit s

noncomputable def vertexWidth (C A s : ℕ) := (A+65*C+13)*degreeLimit s

def rate (C A : ℕ) := 8*(A+65*C+13)+6

theorem originalEnough (A s : ℕ) :
    (A:ℝ)*(s:ℝ)^(9/10:ℝ)≤(originalWidth A s:ℝ) := by
  unfold originalWidth degreeLimit
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)

theorem allRows {K : Type} {l r d k} (G : PortNetwork K) (refs : Fin G.left ⊕ Fin G.right→VertexRecord l r d k)
    (Q : ℕ→VertexRecord l r d k→Prop) (h : ∀i,Q (G.arity i) (refs i)) :
    ∀row∈GraphRows.rows G refs,Q row.1.length row.2 := by
  intro row mem
  rcases List.mem_append.mp mem with hl|hr
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl; exact h (.inl i)
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr; exact h (.inr i)

end Ssc.D1.ReachableLeaf


