-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.volFor_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:25:59.782365+00:00
-- url     : https://prove2.me/submissions/bc768c68-f699-401d-872a-b936fb04b486

import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_61.hex_48.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraNum
import Theorems.hex_14.hex_52.Thm_Formalism_MainNotions_Inhab_idxSigR_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Finset
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (R : Ranks) (g : Fin 2 → ℕ) (hg : ∀ i, (g i).Prime) {Tau : Type} [Fintype Tau] (dsig : Tau → ℝ)
    (hd : ∀ ρ, 0 < dsig ρ) (Dst : ℝ) (hD : 0 < Dst) : 0 < volFor R g dsig Dst :=
  div_pos hD (mul_pos (idxSigR_pos R g hg) (Finset.prod_pos fun ρ _ => hd ρ))
end Formalism.MainNotions.Inhab
