-- Prove2me | solution 1 for GroundTheory.PAdicHodge.SenTateChar.pow_card_sub_one_mem_unitFiltration
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:40:40.896802+00:00
-- url     : https://prove2.me/submissions/99f127ab-da9d-470d-8ebf-0b9717ca7684

import Mathlib
import Definitions.hex_0b.hex_99.Def_GroundTheory_LocalFields_PadicExp
import Definitions.hex_82.hex_f9.Def_GroundTheory_LocalFields_UnitsPowers
import Definitions.hex_71.hex_39.Def_GroundTheory_LocalFields_PrincipalUnitsModule
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Definitions.hex_8c.hex_41.Def_GroundTheory_LocalFields_Examples
import Definitions.hex_03.hex_75.Def_GroundTheory_PAdicHodge_SenTateCharUnitPow
import Theorems.hex_37.hex_06.Thm_GroundTheory_LocalField_teichmuller_pow_card_sub_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.SenTateChar
open GroundTheory.LocalField ValuativeRel IsLocalRing
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP 𝓀[K] p]
namespace GroundTheory.PAdicHodge.SenTateChar
theorem _root_.solution (v : 𝒪[K]ˣ) :
    v ^ (Nat.card 𝓀[K] - 1) ∈ unitFiltration K 1 := by
  have h := pow_mem (unitsMulInvTeichmuller_mem v) (Nat.card 𝓀[K] - 1)
  rwa [mul_pow, inv_pow, teichmuller_pow_card_sub_one, inv_one, mul_one] at h
end GroundTheory.PAdicHodge.SenTateChar
