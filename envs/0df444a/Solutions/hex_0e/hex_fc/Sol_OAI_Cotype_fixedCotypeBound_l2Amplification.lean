-- Prove2me | solution 1 for OAI.Cotype.fixedCotypeBound_l2Amplification
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T21:13:33.403378+00:00
-- url     : https://prove2.me/submissions/11b757c1-b2ba-4880-8ab4-c488382b1b45

import Mathlib
import Definitions.hex_92.hex_f0.Def_Cotype
import Definitions.hex_d1.hex_d4.Def_OAI_Analysis_Cotype_ComplexDualLift
import Definitions.hex_84.hex_2c.Def_OAI_Analysis_Cotype_Cube
import Definitions.hex_65.hex_30.Def_OAI_Analysis_Cotype_Target
import Definitions.hex_7d.hex_c6.Def_OAI_Analysis_Cotype_Moments
import Definitions.hex_a7.hex_2c.Def_OAI_Analysis_Cotype_Fourier
import Definitions.hex_0b.hex_cd.Def_OAI_Analysis_Cotype_ScalarWalsh
import Definitions.hex_3f.hex_f6.Def_OAI_Analysis_Cotype_VectorWalsh
import Definitions.hex_13.hex_ae.Def_OAI_Analysis_Cotype_WalshNorm
import Definitions.hex_c4.hex_bc.Def_OAI_Analysis_Cotype_WalshCoordinates
import Definitions.hex_f0.hex_05.Def_OAI_Analysis_Cotype_WalshDuality
import Definitions.hex_e7.hex_e2.Def_OAI_Analysis_Cotype_CubeNoise
import Definitions.hex_55.hex_df.Def_OAI_Analysis_Cotype_ProjectionProducts
import Definitions.hex_ae.hex_d7.Def_OAI_Analysis_Cotype_UniformL1
import Definitions.hex_62.hex_f4.Def_OAI_Analysis_Cotype_BConvexity
import Definitions.hex_88.hex_06.Def_OAI_Analysis_Cotype_ProjectionAverages
import Definitions.hex_aa.hex_cc.Def_OAI_Analysis_Cotype_ProjectionSemigroup
import Definitions.hex_19.hex_f5.Def_OAI_Analysis_Cotype_ProjectionSemigroupBasics
import Definitions.hex_fb.hex_73.Def_OAI_Analysis_Cotype_ProjectionSpectrum
import Definitions.hex_aa.hex_da.Def_OAI_Analysis_Cotype_ComplexProjectionPolynomial
import Definitions.hex_33.hex_9d.Def_OAI_Analysis_Cotype_ComplexProjectionSpectrum
import Definitions.hex_79.hex_9d.Def_OAI_Analysis_Cotype_ProjectionGenerator
import Definitions.hex_04.hex_e9.Def_OAI_Analysis_Cotype_PowerGapInverse
import Definitions.hex_40.hex_b2.Def_OAI_Analysis_Cotype_ExponentialIntegral
import Definitions.hex_65.hex_c5.Def_OAI_Analysis_Cotype_ProjectionResolvent
import Definitions.hex_96.hex_7d.Def_OAI_Analysis_Cotype_SectorResolvent
import Definitions.hex_75.hex_df.Def_OAI_Analysis_Cotype_FiniteContour
import Definitions.hex_d0.hex_f0.Def_OAI_Analysis_Cotype_NoiseHypercontractivity
import Definitions.hex_9d.hex_47.Def_OAI_Analysis_Cotype_QuadraticTypeTensor
import Definitions.hex_63.hex_d3.Def_OAI_Analysis_Cotype_WalshAmplification
import Definitions.hex_df.hex_a7.Def_OAI_Analysis_Cotype_FiniteL2Dual
import Definitions.hex_fc.hex_44.Def_OAI_Analysis_Cotype_DualMomentLifts
import Definitions.hex_96.hex_79.Def_OAI_Analysis_Cotype_FiniteSupDual
import Definitions.hex_fd.hex_c9.Def_OAI_Analysis_Cotype_PrimalMomentLifts
import Definitions.hex_ee.hex_eb.Def_OAI_Analysis_Cotype_CotypeAmplification

open OAI OAI.Cotype
open scoped BigOperators
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]


omit [DecidableEq Ω] in
theorem solution {m : ℕ} {D : ℝ}
    (h : FixedCotypeBound X m D) : FixedCotypeBound (PiLp 2 (fun _ : Ω => X)) m D := by
  obtain ⟨hD, hb⟩ := h
  refine ⟨hD, fun x => ?_⟩
  have hsq : ∀ a : Ω, ∑ i, ‖x i a‖ ^ 2 ≤ D ^ 2 * cubeL2 X (rademacherSum X (fun i => x i a)) ^ 2 := by
    intro a
    have := hb (fun i => x i a)
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) this 2
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity), mul_pow] at h2
  have hrad : ∀ ε a, (rademacherSum (PiLp 2 (fun _ : Ω => X)) x ε) a = rademacherSum X (fun i => x i a) ε := by
    intro ε a
    simp [rademacherSum]
  have hL : ∑ i, ‖x i‖ ^ 2 = ∑ a, ∑ i, ‖x i a‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2]; rw [Finset.sum_comm]
  have hR : cubeL2 (PiLp 2 (fun _ : Ω => X)) (rademacherSum _ x) ^ 2 =
      ∑ a, cubeL2 X (rademacherSum X (fun i => x i a)) ^ 2 := by
    simp only [cubeL2_sq, average, smul_eq_mul, PiLp.norm_sq_eq_of_L2, hrad, Finset.mul_sum]
    rw [Finset.sum_comm]
  have key : ∑ i, ‖x i‖ ^ 2 ≤ (D * cubeL2 (PiLp 2 (fun _ : Ω => X)) (rademacherSum _ x)) ^ 2 := by
    rw [hL, mul_pow, hR, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => hsq a
  calc Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤ Real.sqrt ((D * cubeL2 _ (rademacherSum _ x)) ^ 2) :=
        Real.sqrt_le_sqrt key
    _ = _ := Real.sqrt_sq (mul_nonneg hD (cubeL2_nonneg _))

