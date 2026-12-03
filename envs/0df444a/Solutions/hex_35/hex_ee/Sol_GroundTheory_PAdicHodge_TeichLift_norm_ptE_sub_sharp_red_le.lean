-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.norm_ptE_sub_sharp_red_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T06:45:52.090975+00:00
-- url     : https://prove2.me/submissions/bcbc7495-230e-4810-bf65-e21230601661

import Mathlib
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Theorems.hex_b1.hex_e1.Thm_GroundTheory_PAdicHodge_TeichLift_tail_mem_int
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {V : Γ} (hV : V ∈ T.int) :
    ‖T.ptE hξ V - T.ptSharp hξ (T.red V)‖ ≤ T.ptRad ξ := by
  have hr0 := T.ptRad_pos' hξ
  have hr1 := T.ptRad_lt_one' hξ
  have ht := T.tail_mem_int hV
  have htc := T.convergesAt_of_mem_int ht hr0 hr1
  have hc1 : ConvergesAt (T.zcoeff (T.teich (T.red V))) (T.ptRad ξ) := T.convergesAt_teich _ _
  have hc2 : ConvergesAt (T.zcoeff (T.π * T.tail V)) (T.ptRad ξ) :=
    T.convergesAt_zcoeff_mul hr0 hr1 (T.convergesAt_π _) htc
  have e : T.ptE hξ V = T.ptSharp hξ (T.red V) + T.ptPi hξ * T.ptE hξ (T.tail V) := by
    conv_lhs => rw [T.eq_teich_add_π_mul_tail V]
    rw [T.ptE_add hξ hc1 hc2, T.ptE_mul hξ (T.convergesAt_π _) htc, ptE_teich, ptE_π]
  rw [e, add_sub_cancel_left, norm_mul, norm_ptPi]
  have h1 : ‖T.ptE hξ (T.tail V)‖ ≤ 1 :=
    (T.norm_ptE_le hξ htc).trans (T.gaussNorm_le_one_of_mem_int ht hr0 hr1.le)
  calc ‖T.coeff (ξ : Γ) 0‖ * ‖T.ptE hξ (T.tail V)‖ ≤ ‖T.coeff (ξ : Γ) 0‖ * 1 :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = T.ptRad ξ := mul_one _
end GroundTheory.PAdicHodge.TeichLift
