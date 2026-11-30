-- Prove2me | Definitions.hex_95.hex_a1.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryLinearization
-- name    : V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryLinearization
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:40:43.072162+00:00
-- url     : https://prove2.me/theorems/95a199bb-7923-412a-a9b7-1296bd30cdf0
-- title:
--   Symmetry Linearization
-- statement:
--   Definitions and structural lemmas for Symmetry Linearization, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/SymmetryLinearization.lean

import Definitions.hex_0c.hex_9f.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_Closure
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.Basic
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
namespace V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower.S5ARepair
def coordinateUnit (i : Fin d) : Point d := fun j ↦ if j = i then 1 else 0
lemma pairing_coordinateUnit (x : Point d) (i : Fin d) :
    O3.pairing (coordinateUnit i) x = x i := by
  simp [O3.pairing, coordinateUnit]
lemma signedLpSymmetry_dual_linearIndependent {p : ℝ}
    {Q Qdual : Point d → Point d} (hsym : SignedLpSymmetry p Q Qdual) :
    LinearIndependent ℝ (fun i : Fin d ↦ Qdual (coordinateUnit i)) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have hpair : O3.pairing (Q (coordinateUnit i))
      (∑ j, a j • Qdual (coordinateUnit j)) = 0 := by
    rw [ha]
    simp [O3.pairing]
  have hpairing := hsym.2.2
  have hcoord : ∀ j : Fin d,
      O3.pairing (Qdual (coordinateUnit j)) (Q (coordinateUnit i)) =
        if j = i then 1 else 0 := by
    intro j
    calc
      O3.pairing (Qdual (coordinateUnit j)) (Q (coordinateUnit i)) =
          pairing (coordinateUnit j) (coordinateUnit i) :=
        hpairing (coordinateUnit j) (coordinateUnit i)
      _ = _ := by
        change O3.pairing (coordinateUnit j) (coordinateUnit i) = _
        rw [pairing_coordinateUnit]
        simp [coordinateUnit]
  rw [← pairingCLM_apply (Q (coordinateUnit i))
    (∑ j, a j • Qdual (coordinateUnit j))] at hpair
  rw [map_sum] at hpair
  simp only [map_smul] at hpair
  simp only [pairingCLM_apply] at hpair
  have hcoord' : ∀ j : Fin d,
      O3.pairing (Q (coordinateUnit i)) (Qdual (coordinateUnit j)) =
        if j = i then 1 else 0 := by
    intro j
    rw [O3.pairing_comm]
    exact hcoord j
  simp_rw [hcoord'] at hpair
  simpa using hpair
noncomputable def signedLpDualBasis {p : ℝ}
    (Q Qdual : Point d → Point d) (hsym : SignedLpSymmetry p Q Qdual) :
    Module.Basis (Fin d) ℝ (Point d) :=
  by
    classical
    exact basisOfPiSpaceOfLinearIndependent
      (signedLpSymmetry_dual_linearIndependent hsym)
end V7.Stage5AboveTwoLowerS5A2Envelope


