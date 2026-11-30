-- Prove2me | Definitions.hex_bb.hex_64.Def_MarkovProcess_V3H_Semigroup_Generation_6c19e644
-- name    : MarkovProcess_V3H_Semigroup_Generation_6c19e644
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-30T07:36:22.740604+00:00
-- url     : https://prove2.me/theorems/bb64a918-3f95-4f28-9724-ba6c0891b9bb
-- title:
--   MarkovProcess: MarkovProcess_V3H_Semigroup_Generation_6c19e644
-- statement:
--   Source-preserving definitions and embedded lemmas from the pinned Scott Armstrong MarkovProcess Lean library.
-- source:
--   https://github.com/scottnarmstrong/MarkovProcess/tree/1f8060caa137731fa08029592019eeaf9d997fe5

import Definitions.hex_2e.hex_cd.Def_MarkovProcess_V3H_Semigroup_Basic_fec91841
import Definitions.hex_7b.hex_5b.Def_MarkovProcess_V3H_Semigroup_ContractiveResolvent_4e63c9ca
import Definitions.hex_32.hex_84.Def_MarkovProcess_V3H_Semigroup_DenseCoreConvergence_48a35d65
import Definitions.hex_e1.hex_5f.Def_MarkovProcess_V3H_Semigroup_Duhamel_d67aa5ca
import Definitions.hex_6c.hex_64.Def_MarkovProcess_V3H_Semigroup_OrbitContinuity_8cf8e1f5
import Definitions.hex_37.hex_f0.Def_MarkovProcess_V3H_Semigroup_PositiveShift_fb2cca50
import Definitions.hex_02.hex_3c.Def_MarkovProcess_V3H_Semigroup_YosidaApproximation_2f7df37a
import Definitions.hex_89.hex_a9.Def_MarkovProcess_V3H_Semigroup_YosidaStrongLimit_932a76ce
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Generation of a contraction semigroup from a contractive resolvent

This file packages the strong limit of the Yosida exponential approximations
as a strongly continuous contraction semigroup.  Strong continuity at zero is
first proved on the range of one resolvent and then extended by density.
-/

open Filter NormedSpace Set Topology

noncomputable section

namespace MarkovProcess.Semigroup

namespace ContractiveResolvent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- On the range of a fixed resolvent, the strong Yosida limit moves a vector
by at most time times a constant independent of time. -/
theorem p2m_embedded_651974665456e0c2
    (R : ContractiveResolvent E) (mu : PositiveShift) (y : E) :
    ∃ C : ℝ, ∀ t : NNReal,
      ‖R.yosidaStrongLimit t (R.operator mu y) - R.operator mu y‖ ≤ (t : ℝ) * C := by
  have hgen := R.cauchySeq_yosidaGenerator_naturalShift_apply_operator mu y
  obtain ⟨C, hC⟩ := hgen.isBounded_range.exists_norm_le
  refine ⟨C, fun t ↦ ?_⟩
  refine le_of_tendsto
    ((R.tendsto_yosidaOperator_naturalShift_apply t (R.operator mu y)).sub
      tendsto_const_nhds).norm ?_
  exact Eventually.of_forall fun n ↦ by
    have hcontract : ∀ s ∈ Icc (0 : ℝ) (t : ℝ),
        ‖exp (s • R.yosidaGenerator (naturalShift n))‖ ≤ 1 := by
      intro s hs
      have h := R.norm_yosidaOperator_le_one (naturalShift n) ⟨s, hs.1⟩
      simp only [yosidaOperator] at h
      exact h
    exact (norm_exp_apply_sub_le (R.yosidaGenerator (naturalShift n))
      (NNReal.coe_nonneg t) hcontract (R.operator mu y)).trans
        (mul_le_mul_of_nonneg_left
          (hC _ ⟨n, rfl⟩) (NNReal.coe_nonneg t))

/-- The strong Yosida limit converges to the identity at time zero on the
range of every fixed resolvent. -/
theorem tendsto_yosidaStrongLimit_apply_operator_zero
    (R : ContractiveResolvent E) (mu : PositiveShift) (y : E) :
    Tendsto (fun t : NNReal ↦ R.yosidaStrongLimit t (R.operator mu y))
      (nhds 0) (nhds (R.operator mu y)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  obtain ⟨C, hC⟩ := R.p2m_embedded_651974665456e0c2 mu y
  refine squeeze_zero (fun t ↦ norm_nonneg _) hC ?_
  have hcoe : Tendsto (fun t : NNReal ↦ (t : ℝ)) (nhds 0) (nhds 0) :=
    NNReal.tendsto_coe.2 tendsto_id
  simpa only [NNReal.coe_zero, zero_mul] using
    (hcoe.mul (tendsto_const_nhds (x := C)))

/-- The strong Yosida limit converges to the identity at time zero on the
whole space. -/
theorem tendsto_yosidaStrongLimit_apply_zero
    (R : ContractiveResolvent E) (x : E) :
    Tendsto (fun t : NNReal ↦ R.yosidaStrongLimit t x) (nhds 0) (nhds x) := by
  let one : PositiveShift := ⟨1, by norm_num⟩
  exact _root_.MarkovProcess.p2m_embedded_1e155cc37a08afa1
    R.yosidaStrongLimit (R.operator one) R.norm_yosidaStrongLimit_le_one
    (R.denseRange one) (R.tendsto_yosidaStrongLimit_apply_operator_zero one) x

/-- The strongly continuous contraction semigroup generated canonically by a
contractive resolvent through its Yosida approximations. -/
def generatedSemigroup (R : ContractiveResolvent E) :
    StronglyContinuousContractionSemigroup E :=
  StronglyContinuousContractionSemigroup.ofTendstoZero
    R.yosidaStrongLimit R.yosidaStrongLimit_zero R.yosidaStrongLimit_add
    R.norm_yosidaStrongLimit_le_one R.tendsto_yosidaStrongLimit_apply_zero

@[simp]
theorem p2m_embedded_b16d889669201472 (R : ContractiveResolvent E) (t : NNReal) :
    R.generatedSemigroup t = R.yosidaStrongLimit t :=
  rfl



end ContractiveResolvent

end MarkovProcess.Semigroup


