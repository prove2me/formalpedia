-- Prove2me | Definitions.hex_38.hex_92.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryClassification
-- name    : V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryClassification
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:58:16.778898+00:00
-- url     : https://prove2.me/theorems/389251cf-013d-574d-b247-c7f331d64faf
-- title:
--   Symmetry Classification
-- statement:
--   Definitions and structural lemmas for Symmetry Classification, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/SymmetryClassification.lean

import Definitions.hex_95.hex_a1.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryLinearization
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_a1.hex_29.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_signedLpSymmetry_Q_add
import Theorems.hex_b8.hex_36.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_signedLpSymmetry_Q_smul
import Theorems.hex_79.hex_e9.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_assemblePiCLM_apply
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage5AboveTwoLower.S5AGlobalC2.assemblePiCLM_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.kernelHessian_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.pairingCLM_apply


set_option autoImplicit true
namespace V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower.S5ARepair
lemma lpPower_coordinateUnit (p : ℝ) (hp : p ≠ 0) (i : Fin d) :
    O3.lpPower p (coordinateUnit i) = 1 := by
  unfold O3.lpPower
  rw [Finset.sum_eq_single i]
  · simp [coordinateUnit, Real.one_rpow]
  · intro j _ hji
    simp [coordinateUnit, hji, Real.zero_rpow hp]
  · intro hi
    exact (hi (Finset.mem_univ _)).elim
lemma lpNorm_coordinateUnit {p : ℝ} (hp : 0 < p) (i : Fin d) :
    O3.lpNorm p (coordinateUnit i) = 1 := by
  unfold O3.lpNorm
  rw [lpPower_coordinateUnit p hp.ne' i]
  exact Real.one_rpow _
lemma signedLpSymmetry_column_ne_zero {p : ℝ} (hp : 2 < p)
    {Q Qdual : Point d → Point d} (hsym : SignedLpSymmetry p Q Qdual)
    (i : Fin d) : Q (coordinateUnit i) ≠ 0 := by
  intro hz
  have hn := hsym.1 (coordinateUnit i)
  change O3.lpNorm p (Q (coordinateUnit i)) =
    O3.lpNorm p (coordinateUnit i) at hn
  rw [hz, O3.lpNorm_zero (by linarith), lpNorm_coordinateUnit (by linarith) i] at hn
  norm_num at hn
noncomputable def signedLpColumnIndex {p : ℝ} (hp : 2 < p)
    (Q Qdual : Point d → Point d) (hsym : SignedLpSymmetry p Q Qdual)
    (i : Fin d) : Fin d :=
  Classical.choose (Function.ne_iff.mp
    (signedLpSymmetry_column_ne_zero hp hsym i))
def signedLpLinearMap {p : ℝ}
    (Q Qdual : Point d → Point d) (hsym : SignedLpSymmetry p Q Qdual) :
    Point d →ₗ[ℝ] Point d where
  toFun := Q
  map_add' := signedLpSymmetry_Q_add hsym
  map_smul' := signedLpSymmetry_Q_smul hsym
end V7.Stage5AboveTwoLowerS5A2Envelope


