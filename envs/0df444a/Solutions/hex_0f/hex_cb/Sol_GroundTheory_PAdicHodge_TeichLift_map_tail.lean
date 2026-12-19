-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.map_tail
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T00:11:09.255302+00:00
-- url     : https://prove2.me/submissions/9825cc70-67e3-484a-a2d9-e941a94b15fa

import Mathlib
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_42.hex_b9.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialV
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
import Theorems.hex_01.hex_4e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_eq_teich_add___mul_tail_16271f5c650a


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
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (Ψ : Γ →+* Γ) (g : L → L) (hred : ∀ x, T.red (Ψ x) = g (T.red x))
    (hπ : Ψ T.π = T.π) (hteich : ∀ c, Ψ (T.teich c) = T.teich (g c)) (x : Γ) :
    Ψ (T.tail x) = T.tail (Ψ x) := by
  have h1 := congrArg Ψ (T.eq_teich_add_π_mul_tail x)
  rw [map_add, map_mul, hteich, hπ] at h1
  have h2 := T.eq_teich_add_π_mul_tail (Ψ x)
  rw [hred] at h2
  have hz : (Ψ (T.tail x) - T.tail (Ψ x)) * T.π = 0 := by linear_combination h2 - h1
  exact sub_eq_zero.1 ((mem_nonZeroDivisors_iff_right.1 T.π_mem_nonZeroDivisors) _ hz)
end GroundTheory.PAdicHodge.TeichLift
