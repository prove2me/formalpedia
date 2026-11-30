-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__LevelValuationRings_hH_hOf_15e4011925d3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:21:47.891686+00:00
-- url     : https://prove2.me/submissions/a15850f2-bc7d-4a88-a918-e7004d4b70e7

import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_5f.hex_3c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatSetting
import Definitions.hex_20.hex_5e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatTies
import Theorems.hex_46.hex_66.Thm_Formalism_FrobeniusOrbits_EFG_coprime_two_pow
import Theorems.hex_26.hex_78.Thm_Formalism_FrobeniusOrbits_Group_coprime_two_pow
import Theorems.hex_25.hex_be.Thm_Formalism_HC_HostRaw_tower_dvd_condN
import Theorems.hex_4b.hex_5d.Thm_Formalism_HC_HostRaw_val_unitOfCoprime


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
variable {R : Ranks} (H : Host R) (p : ℕ)
namespace Formalism.BasicNotions.Examples₂.LevelValuationRings
theorem _root_.solution (hp : p.Prime) (hN : ¬ p ∣ H.condN) (h2 : p ≠ 2) :
    R.hH (hOf H p) = hcl R.e (ZMod.unitOfCoprime p (coprime_two_pow (R := R) p hp h2)) := by
  have hco := hp.coprime_iff_not_dvd.2 hN
  rw [hOf_of_coprime H p hco]
  refine H.art_h _ _ ?_
  rw [ZMod.coe_unitOfCoprime]
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).2 ((H.val_unitOfCoprime hco).of_dvd H.tower_dvd_condN)).symm
end Formalism.BasicNotions.Examples₂.LevelValuationRings
