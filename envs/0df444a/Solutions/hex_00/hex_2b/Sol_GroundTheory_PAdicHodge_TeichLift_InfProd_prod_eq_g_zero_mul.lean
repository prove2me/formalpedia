-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.InfProd.prod_eq_g_zero_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T00:04:40.251322+00:00
-- url     : https://prove2.me/submissions/b84dbfb5-4b18-4f63-930a-737f05b96b6f

import Mathlib
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_42.hex_b9.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialV
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
import Theorems.hex_ec.hex_6d.Thm_GroundTheory_PAdicHodge_TeichLift_InfProd_part_zero
import Theorems.hex_6c.hex_54.Thm_GroundTheory_PAdicHodge_TeichLift_InfProd_prod_eq_part_mul_shift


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
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open Filter Topology
namespace GroundTheory.PAdicHodge.TeichLift
namespace InfProd
theorem _root_.solution {ρ0 : Set.Ioo (0 : ℝ) 1} (F : T.InfProd ρ0) :
    F.prod = F.g 0 * (F.shift 1).prod := by
  rw [F.prod_eq_part_mul_shift 1, InfProd.part_succ, InfProd.part_zero, one_mul]
end InfProd
end GroundTheory.PAdicHodge.TeichLift
