-- Prove2me | Definitions.hex_7e.hex_c6.Def_Spinor_Cl08RealMatrix
-- name    : Spinor_Cl08RealMatrix
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T09:29:46.117819+00:00
-- url     : https://prove2.me/theorems/7ec6616f-27d5-5a97-b814-b73ec8b24026
-- title:
--   Cl08 Real Matrix
-- statement:
--   Definitions and structural lemmas for Cl08 Real Matrix, from Arthur742Ramos (see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned SpinorLean: Real and Complex Spinor Representations and Split-Levi Spin Isometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Cl08RealMatrix.lean

import Definitions.hex_c8.hex_32.Def_Spinor_Cl07RealMatrixProd
import Theorems.hex_f4.hex_1a.Thm_ExteriorAlgebra_finrank_eq_two_pow
import Theorems.hex_d2.hex_9d.Thm_P2M_Spinor_splitWittCliffordAction_apply___f3e9b85c316c
import Theorems.hex_95.hex_39.Thm_P2M_Spinor_wittCliffordAction_apply___ee1bcc6ac502
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_1b.hex_84.Thm_Spinor_coe_basisTransvectionSpinOfDistinctAux
import Theorems.hex_88.hex_52.Thm_Spinor_evenSplitSpin_smul_def
import Theorems.hex_81.hex_14.Thm_Spinor_evenSplitWittCliffordModule_smul
import Theorems.hex_1f.hex_8a.Thm_Spinor_evenWittCliffordModule_smul
import Theorems.hex_14.hex_dc.Thm_Spinor_hyperbolicIsotropicSubmodule_splitIsometryEquivOfIsCompl
import Theorems.hex_27.hex_9e.Thm_Spinor_isotropicSubmodule_ofIsCompl
import Theorems.hex_cc.hex_ad.Thm_Spinor_negativeHalfSpinorCliffordModule_smul
import Theorems.hex_e5.hex_60.Thm_Spinor_negativeSplitWittCliffordModule_smul
import Theorems.hex_4d.hex_a8.Thm_Spinor_negativeWittCliffordModule_smul
import Theorems.hex_40.hex_d9.Thm_Spinor_oddSplitSpin_smul_def
import Theorems.hex_25.hex_02.Thm_Spinor_oddSplitWittCliffordModule_smul
import Theorems.hex_19.hex_75.Thm_Spinor_oddWittCliffordModule_smul
import Theorems.hex_3f.hex_f8.Thm_Spinor_positiveHalfSpinorCliffordModule_smul
import Theorems.hex_f0.hex_31.Thm_Spinor_positiveSplitWittCliffordModule_smul
import Theorems.hex_78.hex_4f.Thm_Spinor_positiveWittCliffordModule_smul
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
import Theorems.hex_d5.hex_a0.Thm_Spinor_splitSpinorCliffordAction_sq_apply
import Theorems.hex_e4.hex_fe.Thm_Spinor_splitSpinorCliffordModule_smul
import Theorems.hex_bc.hex_36.Thm_Spinor_splitWittCliffordAction_sq_apply
import Theorems.hex_d5.hex_df.Thm_Spinor_splitWittCliffordModule_smul
import Theorems.hex_30.hex_8e.Thm_Spinor_splitWittPresentation_W
import Theorems.hex_de.hex_60.Thm_Spinor_splitWittPresentation_iso
import Theorems.hex_30.hex_a4.Thm_Spinor_splitWittPresentation_isotropicSubmodule
import Theorems.hex_4e.hex_c3.Thm_Spinor_splitWittSpinMulAction_smul
import Theorems.hex_00.hex_82.Thm_Spinor_wittCliffordAction_sq_apply
import Theorems.hex_49.hex_84.Thm_Spinor_wittSpinMulAction_smul
attribute [local simp] P2M_Spinor_splitWittCliffordAction_apply___f3e9b85c316c
attribute [local simp] P2M_Spinor_wittCliffordAction_apply___ee1bcc6ac502
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.coe_basisTransvectionSpinOfDistinctAux
attribute [local simp] Spinor.evenSplitSpin_smul_def
attribute [local simp] Spinor.evenSplitWittCliffordModule_smul
attribute [local simp] Spinor.evenWittCliffordModule_smul
attribute [local simp] Spinor.hyperbolicIsotropicSubmodule_splitIsometryEquivOfIsCompl
attribute [local simp] Spinor.isotropicSubmodule_ofIsCompl
attribute [local simp] Spinor.negativeHalfSpinorCliffordModule_smul
attribute [local simp] Spinor.negativeSplitWittCliffordModule_smul
attribute [local simp] Spinor.negativeWittCliffordModule_smul
attribute [local simp] Spinor.oddSplitSpin_smul_def
attribute [local simp] Spinor.oddSplitWittCliffordModule_smul
attribute [local simp] Spinor.oddWittCliffordModule_smul
attribute [local simp] Spinor.positiveHalfSpinorCliffordModule_smul
attribute [local simp] Spinor.positiveSplitWittCliffordModule_smul
attribute [local simp] Spinor.positiveWittCliffordModule_smul
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff
attribute [local simp] Spinor.splitSpinorCliffordAction_sq_apply
attribute [local simp] Spinor.splitSpinorCliffordModule_smul
attribute [local simp] Spinor.splitWittCliffordAction_sq_apply
attribute [local simp] Spinor.splitWittCliffordModule_smul
attribute [local simp] Spinor.splitWittPresentation_W
attribute [local simp] Spinor.splitWittPresentation_iso
attribute [local simp] Spinor.splitWittPresentation_isotropicSubmodule
attribute [local simp] Spinor.splitWittSpinMulAction_smul
attribute [local simp] Spinor.wittCliffordAction_sq_apply
attribute [local simp] Spinor.wittSpinMulAction_smul


set_option autoImplicit false
namespace Spinor
noncomputable section
noncomputable abbrev realCl08Form :
    QuadraticForm ℝ (((((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) :=
  CliffordAlgebra.EquivEven.Q' realCl07Form
@[simp] theorem realCl08Form_apply (a b c d e f g h : ℝ) :
    realCl08Form (((((((a, b), c), d), e), f), g), h) =
      -(a * a + b * b + c * c + d * d + e * e + f * f + g * g + h * h) := by
  simp [realCl08Form, realCl07Form, realCl06Form, realCl05Form]
  ring
noncomputable def realEvenCl08EquivRealMatrix8Prod :
    CliffordAlgebra.even realCl08Form ≃ₐ[ℝ]
      Matrix (Fin 8) (Fin 8) ℝ × Matrix (Fin 8) (Fin 8) ℝ := by
  simpa [realCl08Form] using
    ((CliffordAlgebra.equivEven realCl07Form).symm.trans realCl07EquivRealMatrix8Prod)
abbrev RealMatrix16Block := Matrix (Fin 2) (Fin 2) RealMatrix8Block
set_option linter.unnecessarySeqFocus false in
set_option maxHeartbeats 5000000 in
theorem realCl07ToRealMatrix8BlockProdLin_fst_mul_volume_add_volume_mul_snd
    (v : ((((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) × ℝ)) :
    (realCl07ToRealMatrix8BlockProdLin v).1 * realCl06VolumeBlock +
        realCl06VolumeBlock * (realCl07ToRealMatrix8BlockProdLin v).2 = 0 := by
  obtain ⟨x, r⟩ := v
  let A := realCl06ToRealMatrix8BlockLin x
  let W := realCl06VolumeBlock
  have hanti : A * W + W * A = 0 := by
    simpa [A, W] using realCl06ToRealMatrix8BlockLin_mul_volume_add_volume_mul x
  calc
    (A + r • W) * W + W * (A - r • W) = A * W + W * A := by
      rw [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
      abel
    _ = 0 := hanti
set_option linter.unnecessarySeqFocus false in
set_option maxHeartbeats 5000000 in
theorem realCl07ToRealMatrix8BlockProdLin_volume_mul_fst_add_snd_mul_volume
    (v : ((((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) × ℝ)) :
    realCl06VolumeBlock * (realCl07ToRealMatrix8BlockProdLin v).1 +
        (realCl07ToRealMatrix8BlockProdLin v).2 * realCl06VolumeBlock = 0 := by
  obtain ⟨x, r⟩ := v
  let A := realCl06ToRealMatrix8BlockLin x
  let W := realCl06VolumeBlock
  have hanti : W * A + A * W = 0 := by
    rw [add_comm]
    simpa [A, W] using realCl06ToRealMatrix8BlockLin_mul_volume_add_volume_mul x
  calc
    W * (A + r • W) + (A - r • W) * W = W * A + A * W := by
      rw [mul_add, sub_mul, mul_smul_comm, smul_mul_assoc]
      abel
    _ = 0 := hanti
set_option linter.unnecessarySeqFocus false in
set_option maxHeartbeats 5000000 in
theorem realCl06VolumeBlock_smul_mul_smul (r : ℝ) :
    (r • realCl06VolumeBlock) * (r • realCl06VolumeBlock) =
      algebraMap ℝ RealMatrix8Block (-(r * r)) := by
  rw [smul_mul_assoc, mul_smul_comm, realCl06VolumeBlock_sq]
  simp [Algebra.smul_def]
set_option linter.unnecessarySeqFocus false in
set_option maxHeartbeats 12000000 in
/-- The eight-generator real block-matrix model for `Cl(0,8)`. -/
def realCl08ToRealMatrix16BlockLin :
    (((((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) →ₗ[ℝ] RealMatrix16Block where
  toFun v :=
    let p := realCl07ToRealMatrix8BlockProdLin v.1
    !![p.1, v.2 • realCl06VolumeBlock;
       v.2 • realCl06VolumeBlock, p.2]
  map_add' x y := by
    obtain ⟨x, r⟩ := x
    obtain ⟨y, s⟩ := y
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [map_add, add_smul]
  map_smul' a x := by
    obtain ⟨x, r⟩ := x
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [map_smul, mul_smul]
set_option linter.unnecessarySeqFocus false in
set_option maxHeartbeats 12000000 in
theorem realCl08ToRealMatrix16BlockLin_sq
    (v : (((((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) × ℝ)) :
    realCl08ToRealMatrix16BlockLin v * realCl08ToRealMatrix16BlockLin v =
      algebraMap ℝ RealMatrix16Block (realCl08Form v) := by
  obtain ⟨x, r⟩ := v
  let p := realCl07ToRealMatrix8BlockProdLin x
  have hp := realCl07ToRealMatrix8BlockProdLin_sq x
  have hp1 : p.1 * p.1 = algebraMap ℝ RealMatrix8Block (realCl07Form x) := by
    simpa [p] using congrArg Prod.fst hp
  have hp2 : p.2 * p.2 = algebraMap ℝ RealMatrix8Block (realCl07Form x) := by
    simpa [p] using congrArg Prod.snd hp
  have hW : (r • realCl06VolumeBlock) * (r • realCl06VolumeBlock) =
      algebraMap ℝ RealMatrix8Block (-(r * r)) :=
    realCl06VolumeBlock_smul_mul_smul r
  have h01 :
      p.1 * (r • realCl06VolumeBlock) + (r • realCl06VolumeBlock) * p.2 = 0 := by
    have h := realCl07ToRealMatrix8BlockProdLin_fst_mul_volume_add_volume_mul_snd x
    calc
      p.1 * (r • realCl06VolumeBlock) + (r • realCl06VolumeBlock) * p.2 =
          r • (p.1 * realCl06VolumeBlock + realCl06VolumeBlock * p.2) := by
        rw [mul_smul_comm, smul_mul_assoc, smul_add]
      _ = 0 := by
        simp [p, h]
  have h10 :
      (r • realCl06VolumeBlock) * p.1 + p.2 * (r • realCl06VolumeBlock) = 0 := by
    have h := realCl07ToRealMatrix8BlockProdLin_volume_mul_fst_add_snd_mul_volume x
    calc
      (r • realCl06VolumeBlock) * p.1 + p.2 * (r • realCl06VolumeBlock) =
          r • (realCl06VolumeBlock * p.1 + p.2 * realCl06VolumeBlock) := by
        rw [smul_mul_assoc, mul_smul_comm, smul_add]
      _ = 0 := by
        simp [p, h]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    change
      p.1 * p.1 + (r • realCl06VolumeBlock) * (r • realCl06VolumeBlock) =
        algebraMap ℝ RealMatrix8Block (realCl08Form (x, r))
    rw [hp1, hW, ← map_add]
    congr 1
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    change p.1 * (r • realCl06VolumeBlock) + (r • realCl06VolumeBlock) * p.2 = 0
    exact h01
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    change (r • realCl06VolumeBlock) * p.1 + p.2 * (r • realCl06VolumeBlock) = 0
    exact h10
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    change
      (r • realCl06VolumeBlock) * (r • realCl06VolumeBlock) + p.2 * p.2 =
        algebraMap ℝ RealMatrix8Block (realCl08Form (x, r))
    rw [hp2, hW, add_comm, ← map_add]
    congr 1
noncomputable def realCl08ToRealMatrix16Block :
    CliffordAlgebra realCl08Form →ₐ[ℝ] RealMatrix16Block :=
  CliffordAlgebra.lift realCl08Form ⟨realCl08ToRealMatrix16BlockLin,
    realCl08ToRealMatrix16BlockLin_sq⟩
@[simp]
theorem realCl08ToRealMatrix16Block_ι
    (v : (((((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) × ℝ)) :
    realCl08ToRealMatrix16Block (CliffordAlgebra.ι realCl08Form v) =
      realCl08ToRealMatrix16BlockLin v := by
  simpa [realCl08ToRealMatrix16Block] using
    (CliffordAlgebra.lift_ι_apply realCl08ToRealMatrix16BlockLin
      realCl08ToRealMatrix16BlockLin_sq v)
noncomputable def realCl07IntoCl08Lin :
    ((((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) →ₗ[ℝ] CliffordAlgebra realCl08Form where
  toFun v := CliffordAlgebra.ι realCl08Form (v, 0)
  map_add' x y := by
    simpa using
      (map_add (CliffordAlgebra.ι realCl08Form) (x, (0 : ℝ)) (y, (0 : ℝ)))
  map_smul' a x := by
    simpa using
      (map_smul (CliffordAlgebra.ι realCl08Form) a (x, (0 : ℝ)))
theorem realCl07IntoCl08Lin_sq (v : ((((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) × ℝ)) :
    realCl07IntoCl08Lin v * realCl07IntoCl08Lin v =
      algebraMap ℝ (CliffordAlgebra realCl08Form) (realCl07Form v) := by
  rw [realCl07IntoCl08Lin, LinearMap.coe_mk, AddHom.coe_mk,
    CliffordAlgebra.ι_sq_scalar]
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩ := v
  simp [realCl08Form, realCl07Form, realCl06Form, realCl05Form]
noncomputable def realCl07IntoCl08 :
    CliffordAlgebra realCl07Form →ₐ[ℝ] CliffordAlgebra realCl08Form :=
  CliffordAlgebra.lift realCl07Form ⟨realCl07IntoCl08Lin, realCl07IntoCl08Lin_sq⟩
set_option maxHeartbeats 2000000 in
@[simp]
theorem realCl07IntoCl08_ι (v : ((((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) × ℝ)) :
    realCl07IntoCl08 (CliffordAlgebra.ι realCl07Form v) =
      CliffordAlgebra.ι realCl08Form (v, 0) := by
  simpa [realCl07IntoCl08, realCl07IntoCl08Lin] using
    (CliffordAlgebra.lift_ι_apply realCl07IntoCl08Lin realCl07IntoCl08Lin_sq v)
theorem realCl08ToRealMatrix16Block_realCl07IntoCl08
    (x : CliffordAlgebra realCl07Form) :
    realCl08ToRealMatrix16Block (realCl07IntoCl08 x) =
      let p := realCl07ToRealMatrix8BlockProd x
      !![p.1, 0; 0, p.2] := by
  let F : CliffordAlgebra realCl07Form →ₐ[ℝ] RealMatrix16Block :=
    realCl08ToRealMatrix16Block.comp realCl07IntoCl08
  let G : CliffordAlgebra realCl07Form →ₐ[ℝ] RealMatrix16Block := {
    toFun := fun x =>
      let p := realCl07ToRealMatrix8BlockProd x
      !![p.1, 0; 0, p.2]
    map_zero' := by
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp
    map_one' := by
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp
    map_add' x y := by
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp
    map_mul' x y := by
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    commutes' r := by
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_matrix_apply]
  }
  have hFG : F = G := by
    apply CliffordAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [F, G, realCl08ToRealMatrix16Block_ι, realCl07ToRealMatrix8BlockProd_ι,
        realCl08ToRealMatrix16BlockLin]
  change F x = G x
  rw [hFG]
noncomputable def realCl08EighthGenerator : CliffordAlgebra realCl08Form :=
  CliffordAlgebra.ι realCl08Form
    ((0 : ((((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) × ℝ)), (1 : ℝ))
@[simp]
theorem realCl08ToRealMatrix16Block_eighthGenerator :
    realCl08ToRealMatrix16Block realCl08EighthGenerator =
      !![0, realCl06VolumeBlock; realCl06VolumeBlock, 0] := by
  simp [realCl08EighthGenerator, realCl08ToRealMatrix16BlockLin]
set_option linter.unnecessarySeqFocus false in
set_option maxHeartbeats 12000000 in
theorem realCl08ToRealMatrix16Block_surjective :
    Function.Surjective realCl08ToRealMatrix16Block := by
  intro A
  rcases realCl07ToRealMatrix8BlockProd_surjective (A 0 0, A 1 1) with ⟨x, hx⟩
  let Y : RealMatrix8BlockProd :=
    (-realCl06VolumeBlock * A 1 0, -realCl06VolumeBlock * A 0 1)
  rcases realCl07ToRealMatrix8BlockProd_surjective Y with ⟨y, hy⟩
  refine ⟨realCl07IntoCl08 x + realCl08EighthGenerator * realCl07IntoCl08 y, ?_⟩
  rw [map_add, map_mul, realCl08ToRealMatrix16Block_realCl07IntoCl08 x,
    realCl08ToRealMatrix16Block_realCl07IntoCl08 y,
    realCl08ToRealMatrix16Block_eighthGenerator, hx, hy]
  have h10 : realCl06VolumeBlock * (-realCl06VolumeBlock * A 1 0) = A 1 0 := by
    rw [← mul_assoc, mul_neg, realCl06VolumeBlock_sq]
    simpa only [neg_mul, neg_one_mul, one_mul] using (neg_neg (A 1 0))
  have h01 : realCl06VolumeBlock * (-realCl06VolumeBlock * A 0 1) = A 0 1 := by
    rw [← mul_assoc, mul_neg, realCl06VolumeBlock_sq]
    simpa only [neg_mul, neg_one_mul, one_mul] using (neg_neg (A 0 1))
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · simp [Y]
  · simpa [Y] using h01
  · simpa [Y] using h10
  · simp [Y]
theorem realCl08Clifford_finrank :
    Module.finrank ℝ (CliffordAlgebra realCl08Form) = 256 := by
  letI : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  have hfin :
      Module.finrank ℝ (((((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) = 8 := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_prod]
    norm_num
  calc
    Module.finrank ℝ (CliffordAlgebra realCl08Form) =
        Module.finrank ℝ (ExteriorAlgebra ℝ
          (((((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) × ℝ)) := by
      exact LinearEquiv.finrank_eq (CliffordAlgebra.equivExterior realCl08Form)
    _ = 2 ^ Module.finrank ℝ (((((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) := by
      exact ExteriorAlgebra.finrank_eq_two_pow (K := ℝ)
    _ = 256 := by
      rw [hfin]
      norm_num
theorem realCl08RealMatrix16Block_finrank :
    Module.finrank ℝ RealMatrix16Block = 256 := by
  rw [Module.finrank_matrix]
  norm_num [realCl06RealMatrix8Block_finrank]
theorem realCl08ToRealMatrix16Block_injective :
    Function.Injective realCl08ToRealMatrix16Block := by
  have hcl_succ : Module.finrank ℝ (CliffordAlgebra realCl08Form) = Nat.succ 255 := by
    simpa using realCl08Clifford_finrank
  letI : FiniteDimensional ℝ (CliffordAlgebra realCl08Form) :=
    FiniteDimensional.of_finrank_eq_succ hcl_succ
  have hdim : Module.finrank ℝ (CliffordAlgebra realCl08Form) =
      Module.finrank ℝ RealMatrix16Block := by
    rw [realCl08Clifford_finrank, realCl08RealMatrix16Block_finrank]
  simpa using
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := realCl08ToRealMatrix16Block.toLinearMap) hdim).mpr
      realCl08ToRealMatrix16Block_surjective)
noncomputable def realCl08EquivRealMatrix16Block :
    CliffordAlgebra realCl08Form ≃ₐ[ℝ] RealMatrix16Block :=
  AlgEquiv.ofBijective realCl08ToRealMatrix16Block
    ⟨realCl08ToRealMatrix16Block_injective,
      realCl08ToRealMatrix16Block_surjective⟩
@[simp]
theorem realCl08EquivRealMatrix16Block_apply_ι
    (v : (((((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) × ℝ)) :
    realCl08EquivRealMatrix16Block (CliffordAlgebra.ι realCl08Form v) =
      realCl08ToRealMatrix16BlockLin v := by
  change realCl08ToRealMatrix16Block (CliffordAlgebra.ι realCl08Form v) = _
  simp
noncomputable def realCl08EquivRealMatrix16 :
    CliffordAlgebra realCl08Form ≃ₐ[ℝ] Matrix (Fin 16) (Fin 16) ℝ :=
  realCl08EquivRealMatrix16Block.trans
    ((realMatrix8BlockEquivMatrix8.mapMatrix).trans
      ((Matrix.compAlgEquiv (Fin 2) (Fin 8) ℝ ℝ).trans
        (Matrix.reindexAlgEquiv ℝ ℝ (finProdFinEquiv : Fin 2 × Fin 8 ≃ Fin (2 * 8)))))
namespace RealClassification
noncomputable abbrev Q_0_8 :
    QuadraticForm ℝ (((((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) × ℝ) :=
  realCl08Form
noncomputable def cl_0_8_even_equivMatrix8Prod :
    CliffordAlgebra.even Q_0_8 ≃ₐ[ℝ]
      Matrix (Fin 8) (Fin 8) ℝ × Matrix (Fin 8) (Fin 8) ℝ := by
  simpa [Q_0_8] using realEvenCl08EquivRealMatrix8Prod
noncomputable def cl_0_8_equivMatrix16 :
    CliffordAlgebra Q_0_8 ≃ₐ[ℝ] Matrix (Fin 16) (Fin 16) ℝ := by
  simpa [Q_0_8] using realCl08EquivRealMatrix16
end RealClassification
end
end Spinor


