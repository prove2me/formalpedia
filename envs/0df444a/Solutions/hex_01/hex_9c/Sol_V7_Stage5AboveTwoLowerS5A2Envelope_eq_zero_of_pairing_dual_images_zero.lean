-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.eq_zero_of_pairing_dual_images_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:53:04.134654+00:00
-- url     : https://prove2.me/submissions/366144ff-7efa-451d-a8e4-d29cf1cdc06b

import Definitions.hex_0c.hex_9f.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_Closure
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.Basic
import Definitions.hex_95.hex_a1.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryLinearization
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_17.hex_38.Thm_O3_pairing_comm
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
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
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower.S5ARepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p : ℝ}
    {Q Qdual : Point d → Point d} (hsym : SignedLpSymmetry p Q Qdual)
    {z : Point d} (hz : ∀ i : Fin d,
      O3.pairing (Qdual (coordinateUnit i)) z = 0) : z = 0 := by
  let b := signedLpDualBasis Q Qdual hsym
  have hall : ∀ v : Point d, O3.pairing v z = 0 := by
    intro v
    rw [← b.sum_repr v]
    rw [O3.pairing_comm]
    rw [← pairingCLM_apply z]
    rw [map_sum]
    simp only [map_smul, pairingCLM_apply]
    simp_rw [show ∀ i, b i = Qdual (coordinateUnit i) by
      intro i
      simp [b, signedLpDualBasis]]
    have hz' : ∀ i, O3.pairing z (Qdual (coordinateUnit i)) = 0 := by
      intro i
      rw [O3.pairing_comm]
      exact hz i
    simp_rw [hz']
    simp
  have hself := hall z
  have hsquares : ∑ i, z i ^ (2 : ℕ) = 0 := by
    simpa [O3.pairing, pow_two] using hself
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (z j))).mp hsquares i
      (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp hi
end V7.Stage5AboveTwoLowerS5A2Envelope
