-- Prove2me | solution 1 for DiscreteGroups.sglob.DzFp.conjT_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:55:07.432736+00:00
-- url     : https://prove2.me/submissions/890f9380-b789-4b82-9271-9b4392c50026

import Mathlib
import Definitions.hex_cf.hex_19.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedTil
import Definitions.hex_c4.hex_a7.Def_GroundTheory_AutomorphicForms_FiniteBruhat
import Definitions.hex_cf.hex_c5.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpMat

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
theorem _root_.solution {n : ℕ} (u : GL (Fin n) R) :
    longElt n R * GlobalTheory.CuspRep.invT n R u⁻¹ * (longElt n R)⁻¹ =
      (longElt n R * GlobalTheory.CuspRep.invT n R u * (longElt n R)⁻¹)⁻¹ := by
  rw [map_inv]
  group
end DiscreteGroups.sglob.DzFp
