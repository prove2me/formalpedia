-- Prove2me | solution 1 for StandardModelLagrangian.gauge_kinetic_decomposition
-- status  : ACCEPTED   (disprove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:34:31.568048+00:00
-- url     : https://prove2.me/submissions/abc6c1c0-1ec1-4f7a-9107-2dfa502fb208

import Definitions.hex_50.hex_9f.Def_StandardModelLagrangian_Weyl
import Definitions.hex_71.hex_0d.Def_StandardModelLagrangian_Data
import Definitions.hex_09.hex_f9.Def_StandardModelLagrangian_Gauge
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

open StandardModelLagrangian
open scoped Matrix

private noncomputable def testW (μ : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  if μ = 0 then !![1, 0; 0, -1]
  else if μ = 1 then !![0, (Real.sqrt 2 : ℂ); (Real.sqrt 2 : ℂ), 0]
  else 0

private noncomputable def testData : SMFieldData where
  B := fun _ _ => 0
  W := fun _ μ => testW μ
  G := fun _ _ => 0
  phi := fun _ _ => 0
  leptonL := fun _ _ _ _ => 0
  eR := fun _ _ _ => 0
  nuR := fun _ _ _ => 0
  quarkL := fun _ _ _ _ _ => 0
  uR := fun _ _ _ _ => 0
  dR := fun _ _ _ _ => 0

private noncomputable def testParams : SMParameters where
  g1 := 1
  g2 := 1
  g3 := 1
  thetaW := Real.pi / 2
  v := 1
  mh := 1
  Me := 0
  Mnu := 0
  Mu := 0
  Md := 0

theorem solution : ¬ (∀ (d : SMFieldData) (p : SMParameters) (x : Spacetime),
    gaugeKineticBW d p x =
      -1/4 * aTerm d p x - 1/4 * zTerm d p x - 1/2 * wpmTerm d p x
        + higherOrderGauge d p x) := by
  have hsqrt : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)))
  have ha : aTerm testData testParams 0 = 0 := by
    simp [aTerm, fieldStrengthA, partialDerivR, Amu, testData]
  have hz : zTerm testData testParams 0 = 0 := by
    simp [zTerm, fieldStrengthZ, partialDerivR, Zmu, testData]
  have hwpm : wpmTerm testData testParams 0 = -2 := by
    norm_num [wpmTerm, fieldStrengthWminus, fieldStrengthWplus, derivWplus,
      partialDeriv, Wplus, emCoupling, Amu, testData, testParams, testW,
      raiseIdx2, eta, Fin.sum_univ_succ, hsqrt_ne] <;>
      simp only [Fin.ext_iff, Fin.val_succ, Fin.isValue] <;>
      norm_num [hsqrt_ne]
  have hL : gaugeKineticBW testData testParams 0 = 1 := by
    norm_num [gaugeKineticBW, bTerm, wTerm, fieldStrengthB, fieldStrengthW,
      partialDerivR, partialDerivMat, testData, testParams, testW, raiseMat2, eta,
      Matrix.mul_apply, Matrix.trace, Fin.sum_univ_succ] <;>
      ring_nf <;> simp [hsqrt] <;> norm_num
  have hH : higherOrderGauge testData testParams 0 = 1 := by
    norm_num [higherOrderGauge, commW, freeFieldStrengthW,
      partialDerivMat, testData, testParams, testW, raiseMat2, eta,
      Matrix.mul_apply, Matrix.trace, Fin.sum_univ_succ] <;>
      ring_nf <;> simp [hsqrt] <;> norm_num
  intro h
  have heq := h testData testParams 0
  rw [hL, ha, hz, hwpm, hH] at heq
  norm_num at heq
