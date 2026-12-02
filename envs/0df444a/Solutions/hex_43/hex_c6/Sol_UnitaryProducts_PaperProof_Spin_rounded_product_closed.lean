-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.rounded_product_closed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:27:38.7641+00:00
-- url     : https://prove2.me/submissions/6a765747-76df-4ba0-a73a-3f425542e325

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_d8.hex_f4.Thm_UnitaryProducts_PaperProof_Spin_evol_family
public import Theorems.hex_5c.hex_23.Thm_UnitaryProducts_PaperProof_Spin_unit_product_closed
public import Theorems.hex_13.hex_71.Thm_UnitaryProducts_evol_add
public import Theorems.hex_3a.hex_90.Thm_UnitaryProducts_evol_zero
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
theorem _root_.solution (ω θ : ℝ) {T : ℕ} (hT : 0 < T) :
    evol (family ω θ 1) (1 / 2) * (unitProduct (family ω θ) T).1 *
      evol (family ω θ 0) (-(1 / 2)) =
        evol Z (θ / 2) * step ω (θ / (2 * T)) ^ T := by
  let A := evol X (ω / 4)
  let B := evol X (-(ω / 4))
  have hab : A * B = 1 := by dsimp [A, B]; rw [← evol_add, add_neg_cancel, evol_zero]
  have hba : B * A = 1 := by dsimp [A, B]; rw [← evol_add, neg_add_cancel, evol_zero]
  let u : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := ⟨A, B, hab, hba⟩
  have hX : evol X (ω / 2) = A * A := by
    dsimp [A]
    rw [← evol_add]
    congr 1
    ring
  have hconj : A * (evol Z (-(θ / (2 * T))) * evol X (ω / 2)) * B =
      step ω (θ / (2 * T)) := by
    rw [hX]
    dsimp only [step, A] at *
    simp only [mul_assoc]
    rw [← mul_assoc (evol X (ω / 4)), hab, mul_one, mul_assoc]
  have hpow := u.conj_pow (evol Z (-(θ / (2 * T))) * evol X (ω / 2)) T
  change (A * (evol Z (-(θ / (2 * T))) * evol X (ω / 2)) * B) ^ T =
    A * (evol Z (-(θ / (2 * T))) * evol X (ω / 2)) ^ T * B at hpow
  rw [hconj] at hpow
  rw [evol_family, evol_family, unit_product_closed ω θ hT]
  simp only [mul_one, mul_zero, zero_div, neg_zero, evol_zero, one_mul]
  rw [show (1 / 2 : ℝ) * (ω / 2) = ω / 4 by ring,
    show -(1 / 2 : ℝ) * (ω / 2) = -(ω / 4) by ring]
  have hz : evol Z (-(θ / 2)) * evol Z (θ / 2) = 1 := by
    rw [← evol_add, neg_add_cancel, evol_zero]
  simp only [mul_assoc]
  rw [← mul_assoc (evol Z (-(θ / 2))), hz, one_mul]
  rw [hpow]
  simp only [A, B, mul_assoc]
end UnitaryProducts.PaperProof.Spin
