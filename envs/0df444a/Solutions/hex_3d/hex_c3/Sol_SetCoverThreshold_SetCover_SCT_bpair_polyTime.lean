-- Prove2me | solution 1 for SetCoverThreshold.SetCover.SCT.bpair_polyTime
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:01:00.937314+00:00
-- url     : https://prove2.me/submissions/55c00856-22ef-4ac5-8de4-3479ce664e18

import Definitions.hex_7e.hex_be.Def_SetCoverThreshold_SetCover_SCT_Defs
import Theorems.hex_80.hex_c3.Thm_CookPvsNP_polyTimeComputable_tagged_pair
import Theorems.hex_17.hex_d1.Thm_NadlerCLS_binarize_polyTime
import Theorems.hex_02.hex_8c.Thm_CookPvsNP_polyTimeComputable_comp

set_option autoImplicit false

open CookPvsNP in
theorem SetCoverThreshold.SetCover.SCT.bpair_polyTime_pf {A : Type} [Fintype A]
    (f g : List A → List Bool)
    (hf : PolyTimeComputable f) (hg : PolyTimeComputable g) :
    PolyTimeComputable (fun x => SetCoverThreshold.SetCover.SCT.bpair (f x) (g x)) := by
  have h := polyTimeComputable_comp _ _ (polyTimeComputable_tagged_pair f g hf hg)
    NadlerCLS.binarize_polyTime
  convert h using 1
  funext x
  simp only [Function.comp_apply, SetCoverThreshold.SetCover.SCT.bpair, List.flatMap_append,
    List.flatMap_cons, List.flatMap_map]
  rfl


open CookPvsNP SetCoverThreshold.SetCover SetCoverThreshold.SetCover.SCT in
theorem solution {A : Type} [Fintype A] (f g : List A → List Bool)
    (hf : PolyTimeComputable f) (hg : PolyTimeComputable g) :
    PolyTimeComputable (fun x => bpair (f x) (g x)) := by
  apply SetCoverThreshold.SetCover.SCT.bpair_polyTime_pf <;> assumption
