-- Prove2me | solution 1 for Formalism.L2.Th1.GD.GramDeterminantPositive.iota_hOK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:13:58.676316+00:00
-- url     : https://prove2.me/submissions/0b405ff9-4d73-4de0-948e-00fc44ec6003

import Definitions.hex_6d.hex_b4.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementF
import Definitions.hex_06.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_MatrixFormDiagBlocksBlockEmbed
import Definitions.hex_8a.hex_e7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_EigenCompatOf
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_a5.hex_83.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_le
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.H (cmL CmOK matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom)
open Formalism.L2.Th1.D.GaussNormEstimates (normZ_le)
open Formalism.L2.Th1.GD.GramDeterminantPositive
open GramFrameLatticeLemmas
namespace Formalism.L2.Th1.GD.GramDeterminantPositive
theorem _root_.solution {K : Type} [Field K] (ι : ℂ ≃+* K) (L : PeriodPair) {n : Type} [Fintype n] (h : Matrix n n ℂ) (x y : n → ℂ) :
    ι (hOK L h x y) = ∑ i, ι (x i) * cf ι L h y i := by
  unfold hOK cf
  have e : ((Formalism.L2.Th1.F.area L : ℝ) : ℂ) * matH h x y =
      ∑ i, x i * (((Formalism.L2.Th1.F.area L : ℝ) : ℂ) * ∑ i', h i i' * conj (y i')) := by
    simp only [matH, LinearMap.mk₂'ₛₗ_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e, map_sum]
  simp only [map_mul]
end Formalism.L2.Th1.GD.GramDeterminantPositive
