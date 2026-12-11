-- Prove2me | Definitions.hex_2f.hex_e2.Def_StableMatching_Examples_Basic
-- name    : StableMatching_Examples_Basic
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T07:49:53.666236+00:00
-- url     : https://prove2.me/theorems/2fe2645f-b332-5be7-b09e-e6f8bc257f8f
-- title:
--   A concrete three-by-three stable marriage instance
-- statement:
--   Provides the example sm3 with three men and three women, and typed names m0–m2 and w0–w2 for its agents. This concrete instance illustrates how agents are taken from the types attached to a particular market.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Examples/Basic.lean
--   Lean source: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Examples/Basic.lean#L7-L10, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Examples/Basic.lean#L14-L14, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Examples/Basic.lean#L15-L15, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Examples/Basic.lean#L16-L16
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability

variable {n : ℕ} {smp : StableMatching.SMP n}



namespace StableMatching.Examples

open StableMatching

def sm3 : SMP 3 :=
  SMP.ofRanks
    (fun _ => Equiv.refl (Fin 3))
    (fun _ => Equiv.refl (Fin 3))

def m0 : sm3.Man := ⟨0⟩

def m1 : sm3.Man := ⟨1⟩

def m2 : sm3.Man := ⟨2⟩

def w0 : sm3.Woman := ⟨0⟩

def w1 : sm3.Woman := ⟨1⟩

def w2 : sm3.Woman := ⟨2⟩

end StableMatching.Examples


