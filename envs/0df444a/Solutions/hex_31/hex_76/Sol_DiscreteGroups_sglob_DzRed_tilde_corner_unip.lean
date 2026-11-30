-- Prove2me | solution 1 for DiscreteGroups.sglob.DzRed.tilde_corner_unip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:17:34.741368+00:00
-- url     : https://prove2.me/submissions/b23c0d84-0b22-4a15-87c1-26d39d8b23fa

import Mathlib
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_cf.hex_19.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedTil
import Theorems.hex_5d.hex_ab.Thm_DiscreteGroups_sglob_DzRed_conjT_mem
import Theorems.hex_47.hex_7b.Thm_DiscreteGroups_sglob_DzRed_superDiag_conjT
import Theorems.hex_76.hex_5d.Thm_DiscreteGroups_sglob_DzRed_corner_mul
import Theorems.hex_d4.hex_b4.Thm_DiscreteGroups_sglob_DzRed_corner_inv
import Theorems.hex_4e.hex_d0.Thm_DiscreteGroups_sglob_DzRed_corner_mem
import Theorems.hex_91.hex_8b.Thm_DiscreteGroups_sglob_DzRed_superDiag_corner
import Theorems.hex_dc.hex_7b.Thm_DiscreteGroups_sglob_DzRed_tilde_mul_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzRed
variable {R : Type} [CommRing R]
namespace DiscreteGroups.sglob.DzRed
theorem _root_.solution {m : ℕ} {u : GL (Fin m) R} (hu : u ∈ unipB R (Fin m)) (x : GL (Fin m) R) :
    ∃ u₁ ∈ unipB R (Fin (m + 1)), ∃ u₂ ∈ unipB R (Fin m),
      tilde (corner (u * x)) = u₁ * tilde (corner x) ∧ tilde (u * x) = u₂ * tilde x ∧
        superDiag u₁ = superDiag u₂ := by
  refine ⟨_, conjT_mem (corner_mem hu), _, conjT_mem hu, ?_, tilde_mul_left u x, ?_⟩
  · rw [corner_mul, tilde_mul_left]
  · rw [superDiag_conjT, superDiag_conjT, ← corner_inv, superDiag_corner]
end DiscreteGroups.sglob.DzRed
