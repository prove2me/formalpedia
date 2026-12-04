-- Prove2me | solution 1 for DiscreteGroups.sglob.DzFe.perm_apply_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:38:41.747885+00:00
-- url     : https://prove2.me/submissions/5b7e7eed-bdad-4ab0-a687-b52b6df184ca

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
theorem _root_.solution {α : Type*} (σ : Equiv.Perm α) (x : α) : σ (σ⁻¹ x) = x := Equiv.apply_symm_apply σ x
end DiscreteGroups.sglob.DzFe
