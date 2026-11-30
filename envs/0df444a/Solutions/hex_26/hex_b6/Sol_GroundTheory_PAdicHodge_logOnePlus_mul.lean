-- Prove2me | solution 1 for GroundTheory.PAdicHodge.logOnePlus_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T20:22:34.982305+00:00
-- url     : https://prove2.me/submissions/7ea63f3a-a3fd-4660-a140-7435a1265741

import Mathlib
import Definitions.hex_ae.hex_20.Def_GroundTheory_PAdicHodge_BdRSeries
import Definitions.hex_7d.hex_d8.Def_GroundTheory_PAdicHodge_LogMul
import Theorems.hex_32.hex_df.Thm_GroundTheory_PAdicHodge_truncEval_log_mul
import Theorems.hex_51.hex_b2.Thm_GroundTheory_PAdicHodge_mk_seriesEval_eq_truncEval
import Theorems.hex_d4.hex_83.Thm_GroundTheory_PAdicHodge_eq_of_forall_sub_mem_pow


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
open PowerSeries
variable {B : Type*} [CommRing B] [Algebra ℚ B] {I : Ideal B} [IsAdicComplete I B]
namespace GroundTheory.PAdicHodge
theorem _root_.solution {x y z : B} (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I)
    (hxyz : 1 + z = (1 + x) * (1 + y)) :
    logOnePlus I z hz = logOnePlus I x hx + logOnePlus I y hy := by
  refine eq_of_forall_sub_mem_pow I fun n => ?_
  rw [← Ideal.Quotient.eq, map_add, logOnePlus, logOnePlus, logOnePlus,
    mk_seriesEval_eq_truncEval, mk_seriesEval_eq_truncEval, mk_seriesEval_eq_truncEval]
  exact truncEval_log_mul _ _ _ (by rw [← map_one (Ideal.Quotient.mk (I ^ n)), ← map_add, hxyz,
    map_mul, map_add, map_add, map_one])
end GroundTheory.PAdicHodge
