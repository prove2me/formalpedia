-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.RankTwoDescent.Nz.rot_add_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T01:16:21.465622+00:00
-- url     : https://prove2.me/submissions/cc07b0e2-475b-4232-9ca4-01e5ed9b66f4

import Definitions.hex_d6.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_Entire
import Definitions.hex_9e.hex_5a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_SplitA
import Definitions.hex_55.hex_48.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_IdeleNormEmbeddingNegOneReal
import Theorems.hex_dd.hex_c3.Thm_UpperTheory_ConvolutionTheory_RankTwoDescent_Nz_rot_eq
import Theorems.hex_76.hex_75.Thm_UpperTheory_ConvolutionTheory_RankTwoDescent_Nz_X_add_pi
import Theorems.hex_84.hex_ec.Thm_UpperTheory_ConvolutionTheory_RankTwoDescent_Nz_corner_sc
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e7.hex_06.Thm_GroundTheory_Automorphic_FourierWhittaker_mem_vecLattice
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_f5.hex_36.Thm_UpperTheory_V_TR_CuspSub_IsLocComp_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)
open UpperTheory.V.Af.Smo (EigAt)
open scoped ComplexOrder
open UpperTheory.ConvolutionTheory.RankTwoDescent
open GroundTheory.Automorphic.FourierWhittaker (vecLattice mem_vecLattice)
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.RankTwoDescent UpperTheory.ConvolutionTheory.RankTwoDescent.Nz
variable {E : Type} [Field E] [NumberField E]
namespace UpperTheory.ConvolutionTheory.RankTwoDescent.Nz
theorem _root_.solution (t : ℝ) : rot (t + Real.pi) = Matrix.GeneralLinearGroup.scalar (Fin 2) (TR.infId ℚ (-1)) * rot t := by
  rw [rot_eq, rot_eq, X_add_pi, map_mul]
  congr 1
  exact corner_sc _ _
end UpperTheory.ConvolutionTheory.RankTwoDescent.Nz
