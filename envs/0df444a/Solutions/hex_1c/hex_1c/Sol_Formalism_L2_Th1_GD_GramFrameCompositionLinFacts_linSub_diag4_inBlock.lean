-- Prove2me | solution 1 for Formalism.L2.Th1.GD.GramFrameCompositionLinFacts.linSub_diag4_inBlock
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T09:00:20.200534+00:00
-- url     : https://prove2.me/submissions/397b77bb-0b9d-47be-a440-9451dddea89f

import Definitions.hex_83.hex_24.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementA
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalA
import Definitions.hex_43.hex_f7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_GramFrameCompositionMvExpFact
import Theorems.hex_2a.hex_10.Thm_Formalism_L2_Th1_GD_GramFrameCompositionLinFacts_hasSubst_block
import Theorems.hex_57.hex_92.Thm_Formalism_L2_Th1_GD_GramFrameCompositionLinFacts_inBlock_C
import Theorems.hex_39.hex_d0.Thm_Formalism_L2_Th1_GD_GramFrameCompositionLinFacts_inBlock_X
import Theorems.hex_df.hex_74.Thm_Formalism_L2_Th1_GD_GramFrameCompositionLinFacts_inBlock_sum
import Theorems.hex_af.hex_89.Thm_Formalism_L2_Th1_GD_GramFrameCompositionLinFacts_gramFrameComposition_form_fact
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_ec.hex_29.Thm_Formalism_L2_Th1_G_PairedSquareConstantCoefficients_inBlock_mul
import Theorems.hex_e1.hex_82.Thm_Formalism_L2_Th1_G_TwoKernelNormBounds_hasSubst_lin
import Theorems.hex_1f.hex_1a.Thm_Formalism_L2_Th1_G_linSub_X
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.C
open Formalism.L2.Th1.G
open Formalism.L2.Th1.G.PairedSquareConstantCoefficients
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open Formalism.L2.Th1.GD.GramFrameCompositionLinFacts
variable {K : Type} [Field K]
namespace Formalism.L2.Th1.GD.GramFrameCompositionLinFacts
theorem _root_.solution {n ν : Type} [Finite n] [Fintype ν] (M : n → ν → K) (k : Fin 4)
    (T : MvPowerSeries n K) : linSub (diag4 M) (inBlock k T) = inBlock k (linSub M T) := by
  unfold linSub inBlock
  rw [MvPowerSeries.subst_comp_subst_apply (hasSubst_block k) (hasSubst_lin _),
    MvPowerSeries.subst_comp_subst_apply (hasSubst_lin M) (hasSubst_block k)]
  congr 1
  funext i
  rw [← inBlock, ← linSub, linSub_X, gramFrameComposition_form_fact, inBlock_sum]
  simp only [inBlock_mul, inBlock_C, inBlock_X]
end Formalism.L2.Th1.GD.GramFrameCompositionLinFacts
