-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5F.obsPrefix_eq_map_range
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T18:40:15.117254+00:00
-- url     : https://prove2.me/submissions/ab0badb5-3c9e-4f83-8bcb-7e766640323a

import Definitions.hex_18.hex_ea.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PrefixState
import Definitions.hex_e0.hex_88.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PrefixSync
import Theorems.hex_35.hex_39.Thm_V7_Stage5AboveTwoLowerS5F_obsPrefix_succ

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F
namespace V7.Stage5AboveTwoLowerS5F
theorem _root_.solution (P : PrefixParameters p d T) (t : ℕ) :
    (prefixState P t).obsPrefix =
      (List.range t).map (fun s => (partialOracle P s).observe (query P s)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [obsPrefix_succ, ih, List.range_succ, List.map_append]
      rfl
end V7.Stage5AboveTwoLowerS5F
