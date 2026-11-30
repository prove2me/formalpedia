-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__LevelValuationRings_orbEquiv_idx_42816b87ca5e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T06:53:14.926913+00:00
-- url     : https://prove2.me/submissions/858b4385-9362-4d1b-b399-3a231d7020aa

import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_5f.hex_3c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatSetting
import Definitions.hex_20.hex_5e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatTies
import Theorems.hex_f6.hex_ea.Thm_P2M_Formalism_BasicNotions_Examples__LevelValuationRings_secOf_mk_5f4291daf27a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.LevelValuationRings
open Formalism.MainNotions.G Formalism.FrobeniusOrbits NumberField QuadraticAlgebra
variable {G : Type} [Group G] [Finite G] (g : G)
namespace Formalism.BasicNotions.Examples₂.LevelValuationRings
theorem _root_.solution (T : Set G) (hT : Set.InjOn (fun x => (QuotientGroup.mk x : Quo g)) T) {x : G}
    (hx : x ∈ T) (s : Fin (orderOf g)) : orbEquiv g T ⟨orbIdx g x, s⟩ = x * g ^ (s : ℕ) := by
  show secOf g T (eQuo g (orbIdx g x)) * g ^ (s : ℕ) = x * g ^ (s : ℕ)
  rw [orbIdx, Equiv.apply_symm_apply, secOf_mk g T hT hx]
end Formalism.BasicNotions.Examples₂.LevelValuationRings
