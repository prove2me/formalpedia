-- Prove2me | Definitions.hex_17.hex_70.Def_SscModeCursorBudget
-- name    : SscModeCursorBudget
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:13:18.317409+00:00
-- url     : https://prove2.me/theorems/17701817-9399-505c-9970-719a44abc013
-- title:
--   Bit budget of the exponent cursor
-- statement:
--   Every reachable frontier has a polynomial bound in the number of modes, sum of tier indices and the budget.

import Definitions.hex_57.hex_52.Def_SscModeCursorSpace
import Definitions.hex_0d.hex_9e.Def_SscModeCursorTape

namespace Ssc.D1.ModeCursorTape

open WordCode WordFunction WordRecords ModeCursor

def allowance (m d b : ℕ) := (m+1)*(b+1)*(10*(m+d+b+2)+1)

theorem sizeEntry {m d b : ℕ} (t : Task) (ok : Fits m d b t) : (entry t).length≤5*(m+d+b+2) := by
  obtain ⟨path,tiers,cost⟩ := ok
  simp only [entry,framed,List.length_append,List.length_replicate,List.length_cons,lengthNat,numLength]
  omega

theorem packedSize (ts : List Task) (c : ℕ) (h : ∀t∈ts,(entry t).length≤c) :
    (frontier ts).length≤ts.length*(2*c+1) := by
  induction ts with
  | nil => exact Nat.zero_le _
  | cons t ts ih =>
    have top := h t List.mem_cons_self
    have below := ih (fun u hu=>h u (List.mem_cons_of_mem _ hu))
    change (framed (entry t) (frontier ts)).length≤(ts.length+1)*(2*c+1)
    simp only [framed,List.length_append,List.length_replicate,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem fitsTape {m d b : ℕ} (ts : List Task) (ok : Valid m d b ts) : (frontier ts).length≤allowance m d b := by
  have len := packedSize ts (5*(m+d+b+2)) (fun t h=>sizeEntry t (ok.fits t h))
  unfold allowance
  have scale : 2*(5*(m+d+b+2))=10*(m+d+b+2) := by ring
  rw [scale] at len
  exact len.trans (Nat.mul_le_mul_right _ (stackCount ts ok))

def after (steps : ℕ) (ts : List Task) := (fun s=>(ModeCursor.step s).2)^[steps] ts

theorem reachable (js : List ℕ) (b t : ℕ) : Valid js.length js.sum b (after t [initial js b]) := by
  induction t with
  | zero => exact rootValid js b
  | succ t ih =>
    rw [after,Function.iterate_succ_apply']
    exact advanceValid _ ih

end Ssc.D1.ModeCursorTape


