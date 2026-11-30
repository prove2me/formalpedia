-- Prove2me | solution 1 for ThreeSum.WeightedGlobalTupleDictionaryDecode.decode_length
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T15:02:11.338056+00:00
-- url     : https://prove2.me/submissions/d51f96e6-8b86-4d98-a65a-feecac0a6203

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_73.hex_b3.Def_Submission_Weighted_Global_TernaryTupleDictionaryLookup
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_53.hex_5c.Def_Submission_Weighted_Global_TernaryTupleDictionaryDecode
import Theorems.hex_71.hex_41.Thm_ThreeSum_WeightedGlobalTupleDictionaryDecode_decode_mem
import Theorems.hex_27.hex_65.Thm_ThreeSum_RadixKeyLists_mem_tuples


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalTupleDictionaryDecode
open LightTernarySourceHost
namespace ThreeSum.WeightedGlobalTupleDictionaryDecode
theorem _root_.solution {A : Type*} (base : List A) (r : ℕ) (j : Fin (base.length^r)) :
    (decode base r j).length=r := (RadixKeyLists.mem_tuples _ _ _).mp (decode_mem _ _ _) |>.1
end ThreeSum.WeightedGlobalTupleDictionaryDecode
