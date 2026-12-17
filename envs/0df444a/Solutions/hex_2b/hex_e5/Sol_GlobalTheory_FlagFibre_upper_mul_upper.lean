-- Prove2me | solution 1 for GlobalTheory.FlagFibre.upper_mul_upper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:44:11.828063+00:00
-- url     : https://prove2.me/submissions/d3117730-55e0-4432-9995-6307d8537f96

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityHermitianMetrics
import Definitions.hex_3c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobiDensityWeightedThetaIntegralZero
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_dc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeWeightedRootProductSum
import Definitions.hex_f6.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetTriangularConjugateEqDiagonalRatio
import Definitions.hex_24.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaJacobianDeterminant
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_68.hex_d2.Thm_GlobalTheory_IntegralCombination_sum_eq_zero
import Theorems.hex_fd.hex_68.Thm_GlobalTheory_UU_TwistNonvan_sum_eq_zero
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory Matrix
open GlobalTheory GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.VdmRec GlobalTheory.ArchLim
open GlobalTheory.MixDens (emb jacDens)
open GlobalTheory.FlagFibre (Low uni)
open GlobalTheory.FlagFormDeg (apolar)
open ReciprocityTheory.L2DbarEstimates (V cHess bas)
open scoped ContDiff ComplexOrder Classical
open GlobalTheory GlobalTheory.FlagFibre
namespace GlobalTheory.FlagFibre
theorem _root_.solution {m : ℕ} (N P : Matrix (Fin m) (Fin m) ℂ) (hN : ∀ a c : Fin m, c < a → N a c = 0)
    (hP : ∀ a c : Fin m, c < a → P a c = 0) : ∀ a c : Fin m, c < a → (N * P) a c = 0 := by
  intro a c h
  rw [mul_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  rcases lt_or_ge b a with hb | hb
  · rw [hN a b hb, zero_mul]
  · rw [hP b c (lt_of_lt_of_le h hb), mul_zero]
end GlobalTheory.FlagFibre
