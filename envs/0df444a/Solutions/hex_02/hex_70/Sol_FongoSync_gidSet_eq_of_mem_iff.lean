-- Prove2me | solution 1 for FongoSync.gidSet_eq_of_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T08:02:57.792412+00:00
-- url     : https://prove2.me/submissions/ddfc328e-6588-4cc8-a784-f32b2fd72f11

import Definitions.hex_73.hex_02.Def_FongoSync_Clock
import Definitions.hex_07.hex_86.Def_FongoSync_GidSet
import Theorems.hex_0a.hex_b1.Thm_FongoSync_mem_gidSet
import Theorems.hex_7f.hex_c5.Thm_FongoSync_sorted_gidSet
import Theorems.hex_cd.hex_20.Thm_FongoSync_eq_of_sorted

set_option autoImplicit false
open FongoSync
namespace FongoSync
theorem _root_.solution {l₁ l₂ : List Gid} (same : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    gidSet l₁ = gidSet l₂ :=
  eq_of_sorted (sorted_gidSet l₁) (sorted_gidSet l₂) fun x => by simp [mem_gidSet, same]
end FongoSync
