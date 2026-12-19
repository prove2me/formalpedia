-- Prove2me | Definitions.hex_c0.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_EigComp
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_EigComp
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T02:33:19.830911+00:00
-- url     : https://prove2.me/theorems/c0a106f7-b4fd-521a-a12e-ccc5a2040110
-- title:
--   Eig Comp
-- statement:
--   Definitions and structural lemmas for Eig Comp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/CuspidalNormBounds/EigComp.lean

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_e1.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_RapidDecay
import Definitions.hex_2f.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_UmgOps
import Definitions.hex_3e.hex_f2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_SummandsSpan
import Definitions.hex_78.hex_04.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_ExCusp
import Definitions.hex_0b.hex_26.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_FormsIrr
import Definitions.hex_41.hex_01.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_ClsBasic
import Definitions.hex_fa.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalSatakeAlmostAll
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteSpectrumOfResidual
import Theorems.hex_38.hex_9f.Thm_GlobalTheory_Doubling_IsKFinite_translate
import Theorems.hex_0f.hex_8f.Thm_GlobalTheory_Grow_ModGrowthExp_translate
import Theorems.hex_58.hex_40.Thm_GlobalTheory_Grow_ModGrowth_translate
import Theorems.hex_80.hex_13.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_rightTranslate_of_mem_maxCompact
import Theorems.hex_2e.hex_a9.Thm_GroundTheory_Automorphic_CuspidalSpectrum_IsContRep_translate
import Theorems.hex_8a.hex_3f.Thm_GroundTheory_Automorphic_MultiplicityOne_HasContRep_translate
import Theorems.hex_71.hex_28.Thm_GroundTheory_Automorphic_Reduction_maxCompact_le_normOneGL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Dp UpperTheory.V
noncomputable section
namespace UpperTheory.ConvolutionTheory.BW
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
def k1 : KA E n →* normOneGL E n := Subgroup.inclusion maxCompact_le_normOneGL
def trK (k : KA E n) (φ : cuspForms E n) : cuspForms E n :=
  ⟨rightTranslate (k : AdelicGLn.AdelicGL E n) φ.1, φ.2.1.rightTranslate_of_mem_maxCompact k.2, φ.2.2.translate _⟩
variable (μ : Measure (normOneGL E n)) [μ.IsHaarMeasure]
end UpperTheory.ConvolutionTheory.BW


