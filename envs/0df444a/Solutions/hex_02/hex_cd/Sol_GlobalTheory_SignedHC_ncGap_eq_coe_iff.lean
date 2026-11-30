-- Prove2me | solution 1 for GlobalTheory.SignedHC.ncGap_eq_coe_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:27:07.323336+00:00
-- url     : https://prove2.me/submissions/e2e36d7e-0687-4dd3-85b1-4037cda55b13

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Theorems.hex_e3.hex_6e.Thm_GlobalTheory_SignedHC_le_ncGap_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
open GlobalTheory GlobalTheory.SignedHC
namespace GlobalTheory.SignedHC
theorem _root_.solution {S : SPar} {g : ℚ} : ncGap S = (g : WithTop ℚ) ↔
    (∃ x ∈ S, ∃ y ∈ S, x.2 ≠ y.2 ∧ |x.1 - y.1| = g) ∧ ∀ x ∈ S, ∀ y ∈ S, x.2 ≠ y.2 → g ≤ |x.1 - y.1| := by
  rw [← mem_ncDists, ← le_ncGap_iff]
  exact ⟨fun h => ⟨mem_of_min h, h.ge⟩, fun h => le_antisymm (min_le h.1) h.2⟩
end GlobalTheory.SignedHC
