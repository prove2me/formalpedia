-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.frozen_axis_angle
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:48:21.401466+00:00
-- url     : https://prove2.me/submissions/d711a5fb-95d2-480b-a7c6-7341c46d3950

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_4d.hex_38.Thm_UnitaryProducts_PaperProof_Spin_axis_arctan_coordinates
public import Theorems.hex_a2.hex_9f.Thm_UnitaryProducts_Prose_localSteps_evol_smul_sharp
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory Asymptotics
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts.PaperProof.Spin
theorem _root_.solution {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    evol (a • X - θ • Z) (1 / 2) =
      evol (xz (Real.cos (Real.arctan (θ / a))) (-Real.sin (Real.arctan (θ / a))))
        (Real.sqrt (a ^ 2 + θ ^ 2) / 2) := by
  have hr : Real.sqrt (a ^ 2 + θ ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg _))).ne'
  obtain ⟨hc, hs⟩ := axis_arctan_coordinates ha θ
  have he : a • X - θ • Z = Real.sqrt (a ^ 2 + θ ^ 2) •
      xz (Real.cos (Real.arctan (θ / a))) (-Real.sin (Real.arctan (θ / a))) := by
    rw [hc, hs]
    simp only [xz, neg_smul, smul_add, smul_neg, smul_smul,
      mul_div_cancel₀ _ hr, sub_eq_add_neg]
  rw [he, Prose.localSteps_evol_smul_sharp]
  congr 1
  ring
end UnitaryProducts.PaperProof.Spin
