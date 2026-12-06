-- Prove2me | solution 1 for ssc_d1_enumerate_modes
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:34.899992+00:00
-- url     : https://prove2.me/submissions/b09c9e2a-f7f5-483d-aa1f-2991a26e911e

import Definitions.hex_d6.hex_39.Def_SscModeEnumeration


theorem solution (tiers : List ℕ) (budget : ℕ) :
    (∀ xs, xs ∈ Ssc.D1.exponentLists tiers budget ↔
      xs.length = tiers.length ∧ Ssc.D1.exponentCost tiers xs ≤ budget) ∧
    (Ssc.D1.exponentLists tiers budget).Nodup := by
  induction tiers generalizing budget with
  | nil =>
    constructor
    · intro xs
      cases xs <;> simp [Ssc.D1.exponentLists,Ssc.D1.exponentCost]
    · simp [Ssc.D1.exponentLists]
  | cons j rest ih =>
    constructor
    · intro xs
      cases xs with
      | nil => simp [Ssc.D1.exponentLists]
      | cons x tail =>
        have step : x < budget/(j+1)+1 ↔ (j+1)*x ≤ budget := by
          rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (Nat.succ_pos _), Nat.mul_comm]
        simp only [Ssc.D1.exponentLists, List.mem_flatMap, List.mem_range, List.mem_map,
          List.cons.injEq, List.length_cons, Nat.succ_inj, Ssc.D1.exponentCost, List.zipWith_cons_cons,
          List.sum_cons]
        constructor
        · rintro ⟨z,hz,ys,mem,rfl,rfl⟩
          obtain ⟨len,cost⟩ := (ih _).1 _ |>.mp mem
          exact ⟨len, by change (j+1)*z+Ssc.D1.exponentCost rest ys ≤ budget; have := step.mp hz; omega⟩
        · rintro ⟨len,cost⟩
          change (j+1)*x+Ssc.D1.exponentCost rest tail ≤ budget at cost
          refine ⟨x,step.mpr (by omega),tail, (ih _).1 _ |>.mpr ⟨len, by omega⟩,rfl,rfl⟩
    · apply List.nodup_flatMap.mpr
      refine ⟨fun _ _ => ((ih _).2).map (fun _ _ eq => (List.cons.inj eq).2), ?_⟩
      apply List.nodup_range.imp
      intro x y different zs hx hy
      obtain ⟨xs,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨ys,_,eq⟩ := List.mem_map.mp hy
      exact different (List.cons.inj eq).1.symm
