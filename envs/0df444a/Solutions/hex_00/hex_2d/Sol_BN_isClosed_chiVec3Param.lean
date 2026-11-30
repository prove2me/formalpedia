-- Prove2me | solution 1 for BN.isClosed_chiVec3Param
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:01:41.726224+00:00
-- url     : https://prove2.me/submissions/1eb0fc9e-2670-404f-9545-bd4b377057ad

import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_cf.hex_1e.Def_BN_Spectral_Gram
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Definitions.hex_fa.hex_28.Def_BN_Spectral_Conic
import Theorems.hex_df.hex_05.Thm_BN_continuous_add_vecMulVec
import Theorems.hex_88.hex_9a.Thm_BN_continuous_inner_offEdge_hadamard
import Theorems.hex_28.hex_c1.Thm_BN_mem_pi_Icc_iff
import Theorems.hex_7b.hex_a8.Thm_BN_cVec_one
import Theorems.hex_c6.hex_db.Thm_BN_cVec_two
import Theorems.hex_20.hex_ba.Thm_BN_cVec_zero
import Theorems.hex_7d.hex_48.Thm_BN_configExtendx_castSucc
import Theorems.hex_ec.hex_be.Thm_BN_configExtendx_last
import Theorems.hex_b4.hex_c1.Thm_BN_idxY_eq_iff
import Theorems.hex_cd.hex_10.Thm_BN_idxY_ne_idxZ
import Theorems.hex_7b.hex_2f.Thm_BN_idxY_ne_idxZ0
import Theorems.hex_aa.hex_92.Thm_BN_idxZ_eq_iff
import Theorems.hex_a8.hex_56.Thm_BN_idxZ_ne_idxZ0
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
import Theorems.hex_7e.hex_4f.Thm_BN_row3_one
import Theorems.hex_d4.hex_d7.Thm_BN_row3_two
import Theorems.hex_fe.hex_48.Thm_BN_row3_zero
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
import Theorems.hex_f9.hex_e5.Thm_BN_yVec_one
import Theorems.hex_00.hex_60.Thm_BN_yVec_zero
import Theorems.hex_1f.hex_54.Thm_BN_z0_one
import Theorems.hex_b0.hex_45.Thm_BN_z0_zero
import Theorems.hex_19.hex_4c.Thm_BN_zVec_one
import Theorems.hex_34.hex_bc.Thm_BN_zVec_zero
import Theorems.hex_5c.hex_37.Thm_P2M_BN_configExtend__castSucc_089b21209123
import Theorems.hex_e6.hex_b4.Thm_P2M_BN_configExtend__last_25fc774a4db8
attribute [local simp] BN.cVec_one
attribute [local simp] BN.cVec_two
attribute [local simp] BN.cVec_zero
attribute [local simp] BN.configExtendx_castSucc
attribute [local simp] BN.configExtendx_last
attribute [local simp] BN.idxY_eq_iff
attribute [local simp] BN.idxY_ne_idxZ
attribute [local simp] BN.idxY_ne_idxZ0
attribute [local simp] BN.idxZ_eq_iff
attribute [local simp] BN.idxZ_ne_idxZ0
attribute [local simp] BN.posPart_apply
attribute [local simp] BN.row3_one
attribute [local simp] BN.row3_two
attribute [local simp] BN.row3_zero
attribute [local simp] BN.v_one
attribute [local simp] BN.v_two
attribute [local simp] BN.v_zero
attribute [local simp] BN.yVec_one
attribute [local simp] BN.yVec_zero
attribute [local simp] BN.z0_one
attribute [local simp] BN.z0_zero
attribute [local simp] BN.zVec_one
attribute [local simp] BN.zVec_zero
attribute [local simp] P2M_BN_configExtend__castSucc_089b21209123
attribute [local simp] P2M_BN_configExtend__last_25fc774a4db8



set_option autoImplicit true
open BN
open Matrix Set Submodule
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
set_option linter.unusedSectionVars false
namespace BN
theorem _root_.solution : IsClosed (chiVec3Param G) := by
  have hbox1 : IsClosed {p : (V → ℝ) × (V → ℝ) | ∀ i, p.1 i ∈ Icc (-1 : ℝ) 1} := by
    have : {p : (V → ℝ) × (V → ℝ) | ∀ i, p.1 i ∈ Icc (-1 : ℝ) 1} =
        Prod.fst ⁻¹' univ.pi fun _ => Icc (-1 : ℝ) 1 := by
      ext p
      exact (mem_pi_Icc_iff (u := p.1)).symm
    rw [this]
    exact (isClosed_set_pi fun _ _ => isClosed_Icc).preimage continuous_fst
  have hbox2 : IsClosed {p : (V → ℝ) × (V → ℝ) | ∀ i, p.2 i ∈ Icc (-1 : ℝ) 1} := by
    have : {p : (V → ℝ) × (V → ℝ) | ∀ i, p.2 i ∈ Icc (-1 : ℝ) 1} =
        Prod.snd ⁻¹' univ.pi fun _ => Icc (-1 : ℝ) 1 := by
      ext p
      exact (mem_pi_Icc_iff (u := p.2)).symm
    rw [this]
    exact (isClosed_set_pi fun _ _ => isClosed_Icc).preimage continuous_snd
  have hnorm : IsClosed {p : (V → ℝ) × (V → ℝ) |
      inner (offEdgeMatrix G)
          ((vecMulVec p.1 p.1 + vecMulVec p.2 p.2) ⊙
            (vecMulVec p.1 p.1 + vecMulVec p.2 p.2)) = 1} :=
    isClosed_eq (continuous_inner_offEdge_hadamard.comp continuous_add_vecMulVec)
      continuous_const
  have hnn : IsClosed {p : (V → ℝ) × (V → ℝ) |
      ∀ i j, G.Adj i j → 0 ≤ (vecMulVec p.1 p.1 + vecMulVec p.2 p.2) i j} := by
    have heq : {p : (V → ℝ) × (V → ℝ) |
        ∀ i j, G.Adj i j → 0 ≤ (vecMulVec p.1 p.1 + vecMulVec p.2 p.2) i j} =
        ⋂ i, ⋂ j, {p | G.Adj i j → 0 ≤ (vecMulVec p.1 p.1 + vecMulVec p.2 p.2) i j} := by
      ext p
      simp
    rw [heq]
    refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
    by_cases hij : G.Adj i j
    · simpa [hij] using
        (isClosed_le continuous_const (continuous_add_vecMulVec.matrix_elem i j))
    · simp [hij]
  have : chiVec3Param G =
      {p | ∀ i, p.1 i ∈ Icc (-1 : ℝ) 1} ∩ {p | ∀ i, p.2 i ∈ Icc (-1 : ℝ) 1} ∩
        {p | inner (offEdgeMatrix G)
            ((vecMulVec p.1 p.1 + vecMulVec p.2 p.2) ⊙
              (vecMulVec p.1 p.1 + vecMulVec p.2 p.2)) = 1} ∩
        {p | ∀ i j, G.Adj i j → 0 ≤ (vecMulVec p.1 p.1 + vecMulVec p.2 p.2) i j} := by
    ext p
    simp [chiVec3Param, and_assoc]
  rw [this]
  exact ((hbox1.inter hbox2).inter hnorm).inter hnn
end BN
