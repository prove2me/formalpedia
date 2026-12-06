-- Prove2me | Definitions.hex_fc.hex_13.Def_SscChildFrameMachine
-- name    : SscChildFrameMachine
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:19:38.864391+00:00
-- url     : https://prove2.me/theorems/fc1307fc-7b9a-5cc5-9668-59b98e5121d1
-- title:
--   Input and output interface for constructing child graphs
-- statement:
--   Connects the polynomial child construction to a binary tape request with its actual parent, layout, coordinate, group and packet records.

import Definitions.hex_72.hex_55.Def_SscChildShape

namespace Ssc.D1.ChildFrameMachine

open WordCode WordFunction WordRecords ChildGeometry ChildShape

def request (dir layout tags : List Bool) (a i g : ℕ) :=
  packed (![dir,layout,tags,natWord a,natWord i,natWord g] : Store 6)

def run (x : List Bool) :=
  ChildFrame.build (PackingPair.index 0 x) (PackingPair.index 1 x) (PackingPair.index 2 x)
    (PackingPair.index 3 x).length (PackingPair.index 4 x).length (PackingPair.index 5 x).length

noncomputable def compute : Routine (fun s : Store 1=>run (s 0)) :=
  let field (j : ℕ) := selectWord (argument (0:Fin 1)) (constant j)
  ChildFrame.writeFrame (field 0) (field 1) (field 2) (size (field 3)) (size (field 4)) (size (field 5))

theorem decoded (dir layout tags : List Bool) (a i g : ℕ) :
    run (request dir layout tags a i g)=ChildFrame.build dir layout tags a i g := by
  let s : Store 6 := ![dir,layout,tags,natWord a,natWord i,natWord g]
  have field (j : Fin 6) : PackingPair.index j.val (packed s)=s j := PackingScore.atIndex s j
  change ChildFrame.build (PackingPair.index (0:Fin 6).val (packed s)) (PackingPair.index (1:Fin 6).val (packed s))
    (PackingPair.index (2:Fin 6).val (packed s)) (PackingPair.index (3:Fin 6).val (packed s)).length
    (PackingPair.index (4:Fin 6).val (packed s)).length (PackingPair.index (5:Fin 6).val (packed s)).length=_
  simp only [field]
  change ChildFrame.build dir layout tags (natWord a).length (natWord i).length (natWord g).length=_
  simp only [lengthNat]

end Ssc.D1.ChildFrameMachine


