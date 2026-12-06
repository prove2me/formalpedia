-- Prove2me | Definitions.hex_19.hex_9a.Def_SscIncidences
-- name    : SscIncidences
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:04.690532+00:00
-- url     : https://prove2.me/theorems/199a060e-0d70-5b7e-af4a-cf7600143fd2
-- title:
--   Recovering original endpoints from ordered port lists
-- statement:
--   Tag ordered ports by their vertex index. Searching for an edge in that list gives its owner on this side of an admissible bipartite network.

import Definitions.hex_b7.hex_c1.Def_SscContraction
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card

namespace Ssc.D1

def taggedPorts {V M : ℕ} (port : Fin V → List (Fin M)) : List (Fin V × Fin M) :=
  (List.finRange V).flatMap (fun v => (port v).map (Prod.mk v))

theorem tagEdges {V M : ℕ} (port : Fin V → List (Fin M)) :
    (taggedPorts port).map Prod.snd=(List.finRange V).flatMap port := by
  simp [taggedPorts,List.map_flatMap,List.map_map,Function.comp_def]

/-- Recover the owner by finding the original index in the ordered, tagged port lists. -/
def portOwner {V M : ℕ} (port : Fin V → List (Fin M)) (complete : ((List.finRange V).flatMap port).Perm (List.finRange M))
    (e : Fin M) : Fin V :=
  let tagged := taggedPorts port
  let edges := tagged.map Prod.snd
  have member : e∈edges := by
    change e∈(taggedPorts port).map Prod.snd
    rw [tagEdges]
    exact complete.mem_iff.mpr (List.mem_finRange e)
  let index := edges.idxOf e
  have bounds : index<tagged.length := by simpa [index,edges] using List.idxOf_lt_length_iff.mpr member
  tagged[index].1

end Ssc.D1


