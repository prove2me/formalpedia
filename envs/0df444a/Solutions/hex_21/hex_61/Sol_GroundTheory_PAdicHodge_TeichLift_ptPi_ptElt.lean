-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.ptPi_ptElt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T06:46:52.690361+00:00
-- url     : https://prove2.me/submissions/0c81c88e-357e-4e23-a873-ea7c136977b1

import Mathlib
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_33.hex_5e.Def_GroundTheory_PAdicHodge_ConvergesAtOfNormLeSeq
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_03.hex_14.Thm_GroundTheory_PAdicHodge_TeichLift_isPrimOne_ptElt
import Theorems.hex_e9.hex_41.Thm_GroundTheory_PAdicHodge_TeichLift_ptE_neg
import Theorems.hex_ae.hex_1d.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_ptE___c7280f445e1e
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_ptElt



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {c : L} (hc0 : c ≠ 0) (hc1 : ‖c‖ < 1) :
    T.ptPi (T.isPrimOne_ptElt hc0 hc1) = T.ptSharp (T.isPrimOne_ptElt hc0 hc1) c := by
  set hξ := T.isPrimOne_ptElt hc0 hc1
  have h0 := T.ptE_ξ hξ
  rw [coe_ptElt, sub_eq_add_neg, T.ptE_add hξ (T.convergesAt_π _)
    (T.convergesAt_zcoeff_neg (T.ptRad_pos' hξ) (T.ptRad_lt_one' hξ) (T.convergesAt_teich c _)),
    T.ptE_neg hξ (T.convergesAt_teich c _), ptE_π, ptE_teich] at h0
  exact add_neg_eq_zero.1 h0
end GroundTheory.PAdicHodge.TeichLift
