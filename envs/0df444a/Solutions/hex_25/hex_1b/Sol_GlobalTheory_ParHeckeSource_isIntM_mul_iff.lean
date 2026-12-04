-- Prove2me | solution 1 for GlobalTheory.ParHeckeSource.isIntM_mul_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:28:53.425545+00:00
-- url     : https://prove2.me/submissions/adc332a3-15cb-45ba-a8ac-070941308eb8

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_f1.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricDatumEigenvectorTwoBlockParahoric
import Definitions.hex_c5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LowerDiagonalBlockAsGLMemIntegralGeneralLinear
import Theorems.hex_e1.hex_11.Thm_GlobalTheory_ParHeckeSource_isIntM_mul
import Theorems.hex_fd.hex_da.Thm_GlobalTheory_ParHeckeSource_isIntM_neg
import Theorems.hex_fa.hex_4a.Thm_GlobalTheory_ParHeckeSource_isIntM_zero
import Theorems.hex_cb.hex_d9.Thm_GlobalTheory_ParHeckeSource_isIntM_one
import Theorems.hex_11.hex_2d.Thm_GlobalTheory_ParHeckeSource_isIntM_fromBlocks_iff
import Theorems.hex_ed.hex_81.Thm_GlobalTheory_ParHeckeSource_isIntM_toBlocks
import Theorems.hex_91.hex_1c.Thm_GlobalTheory_ParHeckeSource_isIntM_inv
import Theorems.hex_f0.hex_52.Thm_GlobalTheory_ParHeckeSource_val_nmat
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf



set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
noncomputable section
open GlobalTheory GlobalTheory.ParHeckeSource
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {A D D' : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
namespace GlobalTheory.ParHeckeSource
theorem _root_.solution {x : Matrix (A ⊕ D') (A ⊕ D) k} (hx : InSupp x) {c : Type} (M : Matrix (A ⊕ D) c k) :
    IsIntM (x * M) ↔ IsIntM (fromBlocks (1 : Matrix A A k) 0 0 (schur x) * (nmat (x.toBlocks₁₁⁻¹ * x.toBlocks₁₂)).val * M) := by
  have hxI : IsIntM x := hx.1
  obtain ⟨i11, i12, i21, i22⟩ := isIntM_toBlocks hxI
  have hu : IsUnit x.toBlocks₁₁.det := isUnit_iff_ne_zero.2 hx.det_ne
  have inv11 : IsIntM x.toBlocks₁₁⁻¹ := isIntM_inv i11 hx.2.1
  set L : Matrix (A ⊕ D') (A ⊕ D') k := fromBlocks x.toBlocks₁₁ 0 x.toBlocks₂₁ 1 with hL
  set L' : Matrix (A ⊕ D') (A ⊕ D') k := fromBlocks x.toBlocks₁₁⁻¹ 0 (-(x.toBlocks₂₁ * x.toBlocks₁₁⁻¹)) 1 with hL'
  set Z : Matrix (A ⊕ D') (A ⊕ D) k := fromBlocks (1 : Matrix A A k) 0 0 (schur x) * (nmat (x.toBlocks₁₁⁻¹ * x.toBlocks₁₂)).val
    with hZ
  have e1 : L * Z = x := by
    rw [hL, hZ, val_nmat, fromBlocks_multiply, fromBlocks_multiply]
    conv_rhs => rw [← fromBlocks_toBlocks x]
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    congr 1
    · rw [← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul]
    · rw [schur, ← Matrix.mul_assoc]; abel
  have e2 : L' * L = 1 := by
    rw [hL, hL', fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      nonsing_inv_mul _ hu, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_one, neg_add_cancel, fromBlocks_one]
  have iL : IsIntM L := isIntM_fromBlocks_iff.2 ⟨i11, isIntM_zero, i21, isIntM_one⟩
  have iL' : IsIntM L' := isIntM_fromBlocks_iff.2 ⟨inv11, isIntM_zero, isIntM_neg (isIntM_mul i21 inv11), isIntM_one⟩
  constructor
  · intro h
    have : Z * M = L' * (x * M) := by rw [← e1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e2, Matrix.one_mul]
    rw [this]; exact isIntM_mul iL' h
  · intro h
    rw [← e1, Matrix.mul_assoc]; exact isIntM_mul iL h
end GlobalTheory.ParHeckeSource
