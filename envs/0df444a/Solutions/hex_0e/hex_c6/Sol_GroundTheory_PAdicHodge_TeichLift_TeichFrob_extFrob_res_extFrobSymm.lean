-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.extFrob_res_extFrobSymm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:43:54.934754+00:00
-- url     : https://prove2.me/submissions/33aa5308-792e-49b9-879c-6495e9880a6e

import Mathlib
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Theorems.hex_a5.hex_1b.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_continuous_extFrobSymm
import Theorems.hex_83.hex_4f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRad
import Theorems.hex_f2.hex_17.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRadRoot
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_b8.hex_15.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_continuous_extFrob
import Theorems.hex_88.hex_ef.Thm_GroundTheory_PAdicHodge_TeichLift_coe_incl
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_41.hex_e7.Thm_GroundTheory_PAdicHodge_TeichLift_continuous_res
import Theorems.hex_c6.hex_4b.Thm_GroundTheory_PAdicHodge_TeichLift_res_coe
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0


attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRad
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRadRoot

set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob)
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution {τ σ : Set.Ioo (0 : ℝ) 1} (h : (σ : ℝ) ≤ F.rootRadius τ)
    (h' : ((F.powRadius σ : Set.Ioo (0 : ℝ) 1) : ℝ) ≤ τ) (x : T.RobbaExt τ) :
    F.extFrob σ (T.res h (F.extFrobSymm τ x)) = T.res h' x := by
  induction x using Completion.induction_on with
  | hp =>
    exact isClosed_eq ((F.continuous_extFrob σ).comp ((T.continuous_res h).comp
      (F.continuous_extFrobSymm τ))) (T.continuous_res h')
  | ih b =>
    rw [F.extFrobSymm_coe, res_coe, F.extFrob_coe, res_coe]
    congr 1
    apply Subtype.ext
    rw [coe_econFrob, coe_incl, coe_incl, coe_econFrobSymm, RingEquiv.apply_symm_apply]
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
