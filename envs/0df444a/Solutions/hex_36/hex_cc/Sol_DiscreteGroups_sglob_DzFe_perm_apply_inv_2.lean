-- Prove2me | solution 2 for DiscreteGroups.sglob.DzFe.perm_apply_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:34:33.646756+00:00
-- url     : https://prove2.me/submissions/7b1cb624-f6a4-4fb1-bdd1-a33fd4af7057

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
theorem solution {α : Type*} (σ : Equiv.Perm α) (x : α) : σ (σ⁻¹ x) = x := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
