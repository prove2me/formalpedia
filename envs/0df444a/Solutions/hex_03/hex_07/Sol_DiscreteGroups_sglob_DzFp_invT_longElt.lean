-- Prove2me | solution 1 for DiscreteGroups.sglob.DzFp.invT_longElt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:07:48.568767+00:00
-- url     : https://prove2.me/submissions/76b30d80-e824-4e34-aeb2-203f29990157

import Mathlib
import Definitions.hex_cf.hex_19.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedTil
import Definitions.hex_c4.hex_a7.Def_GroundTheory_AutomorphicForms_FiniteBruhat
import Definitions.hex_cf.hex_c5.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpMat
import Theorems.hex_68.hex_53.Thm_DiscreteGroups_sglob_DzFp_invT_val_apply
import Theorems.hex_71.hex_24.Thm_P2M_DiscreteGroups_sglob_DzFp_rev_eq_iff__9120976d3c2f
import Theorems.hex_b6.hex_26.Thm_DiscreteGroups_sglob_DzRed_longElt_inv
import Theorems.hex_d4.hex_af.Thm_DiscreteGroups_sglob_DzRed_val_longElt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands DiscreteGroups.sglob.DzRed
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFp
variable {R : Type} [CommRing R]
namespace DiscreteGroups.sglob.DzFp
theorem _root_.solution (n : ℕ) : GlobalTheory.CuspRep.invT n R (longElt n R) = longElt n R := by
  ext i j
  rw [invT_val_apply, longElt_inv, val_longElt, val_longElt]
  exact if_congr (rev_eq_iff' i j) rfl rfl
end DiscreteGroups.sglob.DzFp
