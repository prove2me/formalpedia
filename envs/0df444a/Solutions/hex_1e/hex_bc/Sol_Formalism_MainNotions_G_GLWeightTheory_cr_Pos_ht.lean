-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.cr_Pos_ht
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:12:50.325053+00:00
-- url     : https://prove2.me/submissions/15b94c82-62a0-4aba-9819-abc2a0502126

import Definitions.hex_38.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_V2repResIsGLRep
import Definitions.hex_1c.hex_67.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CrRootMem
import Theorems.hex_6c.hex_1d.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_ht_add
import Theorems.hex_86.hex_a7.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_ht_zero
import Theorems.hex_fb.hex_b9.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_ht_root
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ}
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {β : Fin n → ℤ} (h : β ∈ cr_Pos n) : 0 ≤ weightHeight' β := by
  induction h using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨a, b, hab, rfl⟩ := hx
    exact (cr_ht_root a b hab).le
  | zero => rw [cr_ht_zero]
  | add x y _ _ hx hy => rw [cr_ht_add]; omega
end Formalism.MainNotions.G.GLWeightTheory
