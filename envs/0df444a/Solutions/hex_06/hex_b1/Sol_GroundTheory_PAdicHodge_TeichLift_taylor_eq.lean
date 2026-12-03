-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.taylor_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T06:45:33.42194+00:00
-- url     : https://prove2.me/submissions/a2082386-517b-472e-8767-5997e23feb30

import Mathlib
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Theorems.hex_cf.hex_c0.Thm_GroundTheory_PAdicHodge_TeichLift_tay_succ
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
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
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_ptElt
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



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
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
variable (hr : T.ptRad ξ ≤ ρ0)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (x : T.RobbaExt ρ0) (J : ℕ) :
    x = ∑ j ∈ Finset.range (J + 1), T.ξExt ξ ρ0 ^ j *
        T.liftExt ρ0 (T.divStep hξ hr (T.tay hξ hr x j)).z (T.divStep hξ hr (T.tay hξ hr x j)).hV +
      T.ξExt ξ ρ0 ^ (J + 1) * T.tay hξ hr x (J + 1) := by
  induction J with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, pow_one,
      tay_succ]
    exact (T.divStep hξ hr (T.tay hξ hr x 0)).eq
  | succ J ih =>
    rw [Finset.sum_range_succ, T.tay_succ hξ hr x (J + 1)]
    have e := (T.divStep hξ hr (T.tay hξ hr x (J + 1))).eq
    conv_lhs => rw [ih]
    conv_lhs => rw [e]
    ring
end GroundTheory.PAdicHodge.TeichLift
