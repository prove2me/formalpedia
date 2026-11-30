-- Prove2me | solution 1 for GlobalTheory.CxCoh.VertSurj.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:31:17.520012+00:00
-- url     : https://prove2.me/submissions/fe7c073c-4eb4-4c8b-bd6b-391894c4dfad

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_8c.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalH1SurjectiveUniverses
import Theorems.hex_b4.hex_7d.Thm_GlobalTheory_CxCoh_VertSurj_surj_of_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.CxCoh
open GlobalTheory GlobalTheory.CxCoh GlobalTheory.CxCoh.VertSurj
universe a b
namespace GlobalTheory.CxCoh.VertSurj
theorem _root_.solution : VertHas.{a, b} (fun m ↦ Function.Surjective m.h1) := by
  intro C _ C' _ K K' m hQ
  exact surj_of_id m.vert rfl hQ
end GlobalTheory.CxCoh.VertSurj
