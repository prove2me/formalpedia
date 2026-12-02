-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.full_turn_frozen_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:24:31.262546+00:00
-- url     : https://prove2.me/submissions/7bc7c528-58ea-4618-bdf1-c7f33f8c3c9b

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_34.hex_61.Thm_UnitaryProducts_PaperProof_Spin_xz_evol_spectrum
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
theorem _root_.solution (θ : ℝ) (T : ℕ) :
    spectrum ℂ (evol (((2 * π * T : ℝ) • X) - θ • Z) (1 / 2)) =
      {Complex.exp (-I * ((Real.sqrt (4 * π ^ 2 * (T : ℝ) ^ 2 + θ ^ 2) / 2 : ℝ) : ℂ)),
        Complex.exp (I * ((Real.sqrt (4 * π ^ 2 * (T : ℝ) ^ 2 + θ ^ 2) / 2 : ℝ) : ℂ))} := by
  have hgen : ((2 * π * T : ℝ) • X) - θ • Z = xz (2 * π * T) (-θ) := by
    simp only [xz, neg_smul, sub_eq_add_neg]
  rw [hgen, xz_evol_spectrum]
  have hrad : (2 * π * (T : ℝ)) ^ 2 + (-θ) ^ 2 = 4 * π ^ 2 * (T : ℝ) ^ 2 + θ ^ 2 := by ring
  rw [hrad]
end UnitaryProducts.PaperProof.Spin
