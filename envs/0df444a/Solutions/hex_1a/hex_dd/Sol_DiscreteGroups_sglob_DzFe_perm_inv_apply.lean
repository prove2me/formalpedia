-- Prove2me | solution 1 for DiscreteGroups.sglob.DzFe.perm_inv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:37:21.085559+00:00
-- url     : https://prove2.me/submissions/0ba29e93-8316-47c9-82a1-e17968d38224

import Mathlib
import Definitions.hex_c4.hex_9a.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeCut
import Definitions.hex_cf.hex_19.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedTil
import Definitions.hex_f9.hex_57.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeCyc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.LocLanglands
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ}
namespace DiscreteGroups.sglob.DzFe
theorem _root_.solution {α : Type*} (σ : Equiv.Perm α) (x : α) : σ⁻¹ (σ x) = x := Equiv.symm_apply_apply σ x
end DiscreteGroups.sglob.DzFe
