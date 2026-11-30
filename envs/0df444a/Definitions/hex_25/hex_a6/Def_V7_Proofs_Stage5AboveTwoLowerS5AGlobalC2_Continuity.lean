-- Prove2me | Definitions.hex_25.hex_a6.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Continuity
-- name    : V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Continuity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:15:06.414289+00:00
-- url     : https://prove2.me/theorems/25a6b1e1-c946-4b5e-85e9-a4b19179bd5d
-- title:
--   Continuity
-- statement:
--   Definitions and structural lemmas for Continuity, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AGlobalC2/Continuity.lean

import Definitions.hex_8a.hex_6c.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Core
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.kernelHessian_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.pairingCLM_apply


set_option autoImplicit true
open scoped BigOperators
namespace V7.Stage5AboveTwoLower.S5AGlobalC2
open S5ARepair S5AFinalRepair S5AHessianContinuity
noncomputable def pairingCLMLinear {d : ℕ} :
    Point d →ₗ[ℝ] (Point d →L[ℝ] ℝ) where
  toFun := pairingCLM
  map_add' g k := by
    ext h
    simp only [add_apply, pairingCLM_apply, O3.pairing, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  map_smul' c g := by
    ext h
    simp only [smul_apply, pairingCLM_apply, O3.pairing, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
noncomputable def pairingCLMCLM {d : ℕ} :
    Point d →L[ℝ] (Point d →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap (pairingCLMLinear (d := d))
@[simp] lemma pairingCLMCLM_apply {d : ℕ} (g : Point d) :
    pairingCLMCLM g = pairingCLM g := rfl
noncomputable def assemblePiLinear {d : ℕ} :
    ((i : Fin d) → Point d →L[ℝ] ℝ) →ₗ[ℝ] (Point d →L[ℝ] Point d) where
  toFun := ContinuousLinearMap.pi
  map_add' f g := by
    ext h i
    simp
  map_smul' c f := by
    ext h i
    simp
noncomputable def assemblePiCLM {d : ℕ} :
    ((i : Fin d) → Point d →L[ℝ] ℝ) →L[ℝ] (Point d →L[ℝ] Point d) :=
  LinearMap.toContinuousLinearMap (assemblePiLinear (d := d))
end V7.Stage5AboveTwoLower.S5AGlobalC2


