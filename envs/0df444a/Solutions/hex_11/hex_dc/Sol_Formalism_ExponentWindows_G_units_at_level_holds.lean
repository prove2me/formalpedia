-- Prove2me | solution 1 for Formalism.ExponentWindows.G.units_at_level_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T09:37:40.819988+00:00
-- url     : https://prove2.me/submissions/6d99fd1b-d95f-4cf1-a0a7-9c44a973930b

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Theorems.hex_d3.hex_d6.Thm_Formalism_ExponentWindows_G_PT_unit_smul_mem
import Theorems.hex_fb.hex_01.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_fil_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
open PT
namespace Formalism.ExponentWindows.G
theorem _root_.solution : UnitsAtOf := by
  intro O _ B n V _ _ L c ell Λ r S LL _ _ Ks _ _ Δ D _ _ R hu hF s hs
  refine ⟨fun e he => ?_, fun s' hs' hne e he => ?_⟩
  · rw [R.mem_Nl s hs, R.pr_smul] at he
    rw [R.mem_Nl s hs]
    exact unit_smul_mem (fil_mono (hF s hs)) (hu s hs).1 he
  · rw [R.mem_Nl s hs, R.pr_smul] at he
    rw [R.mem_Nl s hs]
    exact unit_smul_mem (fil_mono (hF s hs)) ((hu s hs).2 s' hs' hne) he
end Formalism.ExponentWindows.G
