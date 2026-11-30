-- Prove2me | Definitions.hex_af.hex_df.Def_V7_Proofs_Anchor
-- name    : V7_Proofs_Anchor
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:00:20.705002+00:00
-- url     : https://prove2.me/theorems/afdf9e68-a3b3-5692-815b-c4171be24cc1
-- title:
--   Anchor
-- statement:
--   Definitions and structural lemmas for Anchor, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Anchor.lean

import Definitions.hex_47.hex_89.Def_V7_Proofs_GuardAdapters
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right


set_option autoImplicit true
namespace V7
noncomputable def toAdmissibleInstance (p : ℝ) (hp : 1 < p)
    (input : MethodInput d) (inst : PositiveInstance p d input.x0)
    (hip : input.p = p) (heps : 0 < input.eps)
    (hsec : SecantInitialization input inst.oracle) :
    O3.AdmissibleInstance d p where
  f := inst.oracle.value
  grad := inst.oracle.gradient
  L := inst.L
  eps := input.eps
  x0 := input.x0
  z0 := input.z0
  M0 := input.M0
  p_gt_one := hp
  L_pos := inst.L_pos
  eps_pos := heps
  gradient_spec := inst.coordinateGradient
  convex := inst.convex
  minimizer_nonempty := inst.minimizerNonempty
  smooth := inst.smooth
  secant := by
    rcases hsec with ⟨hx, hg, hM, hMpos⟩
    refine ⟨hx, hg, ?_, hMpos⟩
    simpa [hip] using hM
end V7


