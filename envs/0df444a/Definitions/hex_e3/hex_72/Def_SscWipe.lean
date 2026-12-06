-- Prove2me | Definitions.hex_e3.hex_72.Def_SscWipe
-- name    : SscWipe
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:35.591028+00:00
-- url     : https://prove2.me/theorems/e37278fc-e7e6-5dd2-b06c-f295e8649959
-- title:
--   Clear private work registers
-- statement:
--   A finite program clears every register outside the retained output interface.

import Definitions.hex_2b.hex_f0.Def_SscLoopResources

namespace Ssc.WordCode.Wipe

open Block Resources

def erase {v} (xs : List (Fin v)) := series (xs.map clear)

theorem polynomial {v} (xs : List (Fin v)) : Poly (erase xs) := by
  apply series_poly; intro a h; obtain ⟨i,_,rfl⟩ := List.mem_map.mp h; exact clear_poly i

theorem atRegister {v} (xs : List (Fin v)) (s : Store v) (j : Fin v) :
    (erase xs).proc.result s j=(if j∈xs then [] else s j) := by
  induction xs generalizing s with
  | nil => simp [erase,series,skip]
  | cons x xs ih =>
    change (erase xs).proc.result ((clear x).proc.result s) j=_
    rw [ih]
    by_cases a : j∈xs
    · simp [a]
    · by_cases e : j=x <;> simp [a,e,clear,Function.update_of_ne]

def except {v} (keep : List (Fin v)) := erase ((List.finRange v).filter (fun j=>decide (j∉keep)))

theorem result {v} (keep : List (Fin v)) (s : Store v) (j : Fin v) :
    (except keep).proc.result s j=(if j∈keep then s j else []) := by
  rw [except,atRegister]; by_cases h : j∈keep <;> simp [h]

end Ssc.WordCode.Wipe


