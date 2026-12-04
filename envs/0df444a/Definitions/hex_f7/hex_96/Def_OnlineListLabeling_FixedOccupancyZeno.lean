-- Prove2me | Definitions.hex_f7.hex_96.Def_OnlineListLabeling_FixedOccupancyZeno
-- name    : OnlineListLabeling_FixedOccupancyZeno
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-03T23:43:07.495327+00:00
-- url     : https://prove2.me/theorems/f7968bd1-44c4-5ef5-be14-9e7f457ceb97
-- title:
--   Fixed-occupancy shifted Zeno law
-- statement:
--   The reference count for the Zeno candidate windows stays fixed through a real edit. The law pairs two equal-occupancy ambient endpoints using one shift and shared priorities, with the edited real item exchanged for a dummy.
-- source:
--   Correction to Bender et al., https://arxiv.org/pdf/2203.02763#page=15 (Theorem 14), using Lemma 6 on PDF page 11.

import Definitions.hex_82.hex_e1.Def_OnlineListLabeling_ZenoEmbedding

namespace OnlineListLabeling

/-- The reference count `K` determines every window, even at actual count `a = K - 1`. -/
noncomputable def fixedAmbientLayout (M K a : ℕ) (η : ℝ) (p : Priority) : RawLayout a :=
  if K < 32 ∨ η * K ≤ 2 then fun j => j.val
  else fun j => (buildZenoTree K η p (Nat.log2 M + 1) ⟨0, 0, a, 0, M⟩).slot j

/-- Keep the relative priorities of all ranks except `r`. -/
def Priority.erase {k : ℕ} (p : Priority) (r : Fin (k + 1)) : Priority :=
  fun level j => if hj : j < k then p level (r.succAbove ⟨j, hj⟩).val else 0

/-- One ambient deletion, with the larger count used as the reference on both sides. -/
noncomputable def fixedAmbientPair (M k : ℕ) (η : ℝ) (r : Fin (k + 1))
    (table : PriorityTable M (k + 1)) : LayoutPair k :=
  let p := table.priority
  (fixedAmbientLayout M (k + 1) k η (p.erase r), fixedAmbientLayout M (k + 1) (k + 1) η p)

noncomputable def fixedAmbientEditCost (M k : ℕ) (η : ℝ) (r : Fin (k + 1)) : ℝ :=
  mean fun table : PriorityTable M (k + 1) =>
    let pair := fixedAmbientPair M k η r table
    editCost r pair.1 pair.2

/-- The endpoints restrict one priority table on the union of the ambient item sets.
The new real item is at union rank `q + r`. The first upper dummy is at union rank
`q + n + 1`, after all the larger endpoint's real items. -/
noncomputable def fixedShiftPair {m d n : ℕ} (η : ℝ) (h : n + 1 ≤ d)
    (q : Fin (m + 1)) (r : Fin (n + 1))
    (table : PriorityTable (2 * m) (m + d + 1)) : LayoutPair n :=
  let x : Fin (m + d + 1) := ⟨q.val + r.val, by omega⟩
  let z : Fin (m + d + 1) := ⟨q.val + n + 1, by omega⟩
  let small := fixedAmbientLayout (2 * m) (m + d) (m + d) η (table.priority.erase x)
  let large := fixedAmbientLayout (2 * m) (m + d) (m + d) η (table.priority.erase z)
  (fun i => small ⟨q.val + i.val, by omega⟩ - q.val,
    fun i => large ⟨q.val + i.val, by omega⟩ - q.val)

/-- Smaller/larger endpoint law of the dummy exchange, for either edit direction. -/
noncomputable def fixedShiftZenoLaw (m d n : ℕ) (η : ℝ) (r : Fin (n + 1)) :
    PMF (LayoutPair n) :=
  if h : n + 1 ≤ d then
    (PMF.uniformOfFintype (Fin (m + 1))).bind fun q =>
      (PMF.uniformOfFintype (PriorityTable (2 * m) (m + d + 1))).map
        (fixedShiftPair η h q r)
  else PMF.pure (fun _ => 0, fun _ => 0)

end OnlineListLabeling


