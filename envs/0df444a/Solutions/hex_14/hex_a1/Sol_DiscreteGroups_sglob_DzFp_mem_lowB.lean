-- Prove2me | solution 1 for DiscreteGroups.sglob.DzFp.mem_lowB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:52:50.702668+00:00
-- url     : https://prove2.me/submissions/5f0240b7-782f-4ce0-9cc8-ce65d0d4b8b4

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
namespace DiscreteGroups.sglob.DzFp
theorem _root_.solution {n : ℕ} {g : GL (Fin n) k} :
    g ∈ lowB k n ↔ ∀ i j : Fin n, i < j → (g : Matrix (Fin n) (Fin n) k) i j = 0 :=
  ⟨fun h i j hij => h hij, fun h _ _ hij => h _ _ hij⟩
end DiscreteGroups.sglob.DzFp
