-- Prove2me | Definitions.hex_74.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_HeightTwoBlocks_CompZero
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_HeightTwoBlocks_CompZero
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T02:45:41.404611+00:00
-- url     : https://prove2.me/theorems/74d9f089-e425-5ff0-a7b5-5fac66cc721c
-- title:
--   Comp Zero
-- statement:
--   Definitions and structural lemmas for Comp Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/SpectralOperatorNorms/HeightTwoBlocks/CompZero.lean

import Definitions.hex_90.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_HeightTwoBlocks_UnfZero
import Definitions.hex_26.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_HeightTwoBlocks_FixRep
import Definitions.hex_f5.hex_d9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_DatDatum
import Definitions.hex_96.hex_ed.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_GoodSmul
import Definitions.hex_2f.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_UmgOps
import Definitions.hex_a9.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_CuspUmg
import Definitions.hex_e1.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_RapidDecay
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Set Filter Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Adel PositivityTheory.Rg.Tf.IntegralApplyAeEq
open scoped ENNReal NumberField.AdeleRing InnerProductSpace ComplexConjugate
open UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
open GlobalTheory.CuspRep UpperTheory.ConvolutionTheory.BW
namespace UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX
attribute [local instance 100000] MeasurableSpace.pi
variable {K : Type} [Field K] [NumberField K]
variable [IsTotallyComplex K]
end UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX


