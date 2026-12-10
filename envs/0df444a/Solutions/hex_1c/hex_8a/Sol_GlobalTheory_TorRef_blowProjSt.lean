-- Prove2me | solution 1 for GlobalTheory.TorRef.blowProjSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T11:48:45.272727+00:00
-- url     : https://prove2.me/submissions/2be73990-f87f-4487-8bd0-94f9016b246d

import Mathlib
import Definitions.hex_43.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomExtNormalSt
import Definitions.hex_a7.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSectionOfIsIsoRestrict
import Definitions.hex_85.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowProjSt
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_ProjBlowup_exists_blowup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TorRef
namespace GlobalTheory.TorRef
theorem _root_.solution : BlowProjSt := fun _ _ _ _ s J hs =>
  let ⟨X', π, hb, hp, _⟩ := GlobalTheory.ProjBlowup.exists_blowup s hs J
  ⟨X', π, hb, hp⟩
end GlobalTheory.TorRef
