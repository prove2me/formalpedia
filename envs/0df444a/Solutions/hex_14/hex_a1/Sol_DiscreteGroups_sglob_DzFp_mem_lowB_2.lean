-- Prove2me | solution 2 for DiscreteGroups.sglob.DzFp.mem_lowB
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:47:14.985289+00:00
-- url     : https://prove2.me/submissions/e4a3b58a-1db3-40d9-a558-97b46a8b9d56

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
variable {k : Type} [Field k]
theorem solution {n : ℕ} {g : GL (Fin n) k} :
    g ∈ lowB k n ↔ ∀ i j : Fin n, i < j → (g : Matrix (Fin n) (Fin n) k) i j = 0 := by 
  exact Iff.rfl
