-- Prove2me | solution 2 for Scott1980.Neighborhood.ApproximableMap.fixElement_eq_of_commuting_bot
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T05:17:22.349845+00:00
-- url     : https://prove2.me/submissions/6cc66543-5fcc-4bf4-a140-049322a403cd

import Theorems.hex_bf.hex_32.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_idMap
import Theorems.hex_b1.hex_31.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_comp
import Definitions.hex_23.hex_e1.Def_Scott1980_Neighborhood_Exercise407
import Definitions.hex_72.hex_5a.Def_Scott1980_Neighborhood_Exercise509
import Mathlib.Tactic
set_option maxHeartbeats 1000000

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap
theorem _root_.solution {f g : ApproximableMap V V} (hcomm : f.comp g = g.comp f)
    (hbot : f.toElementMap V.bot = g.toElementMap V.bot) :
    f.fixElement = g.fixElement  := by
  have comm_app : ∀ z, f.toElementMap (g.toElementMap z) = g.toElementMap (f.toElementMap z) := by
    intro z
    rw [← ApproximableMap.toElementMap_comp, ← ApproximableMap.toElementMap_comp, hcomm]
  have hz : ∀ (h : ApproximableMap V V) (z), (h.iterMap 0).toElementMap z = z := by
    intro h z; show (idMap V).toElementMap z = z; exact ApproximableMap.toElementMap_idMap z
  have hs : ∀ (h : ApproximableMap V V) (n) (z),
      (h.iterMap (n+1)).toElementMap z = h.toElementMap ((h.iterMap n).toElementMap z) := by
    intro h n z
    show (h.comp (h.iterMap n)).toElementMap z = _
    rw [ApproximableMap.toElementMap_comp]
  have gcomm : ∀ n z, (g.iterMap n).toElementMap (f.toElementMap z) = f.toElementMap ((g.iterMap n).toElementMap z) := by
    intro n
    induction n with
    | zero => intro z; rw [hz, hz]
    | succ n ih => intro z; rw [hs, hs, ih, ← comm_app]
  have shift : ∀ n z, (g.iterMap n).toElementMap (g.toElementMap z) = g.toElementMap ((g.iterMap n).toElementMap z) := by
    intro n
    induction n with
    | zero => intro z; rw [hz, hz]
    | succ n ih => intro z; rw [hs, hs, ih]
  have key : ∀ n, f.iterElem n = g.iterElem n := by
    intro n
    unfold ApproximableMap.iterElem
    induction n with
    | zero => rw [hz, hz]
    | succ n ih => rw [hs, ih, ← gcomm, hbot, shift, ← hs]
  apply NeighborhoodSystem.Element.ext
  intro X
  show (∃ n, (f.iterMap n).rel V.master X) ↔ (∃ n, (g.iterMap n).rel V.master X)
  refine exists_congr (fun n => ?_)
  rw [← ApproximableMap.mem_iterElem, ← ApproximableMap.mem_iterElem, key]

