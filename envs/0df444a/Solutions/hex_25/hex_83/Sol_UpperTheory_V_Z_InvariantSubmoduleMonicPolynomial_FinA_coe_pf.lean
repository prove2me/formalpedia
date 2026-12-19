-- Prove2me | solution 1 for UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.FinA.coe_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T02:24:54.656497+00:00
-- url     : https://prove2.me/submissions/92cc85f9-2af0-4032-8d37-a2055f48ea51

import Definitions.hex_d7.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_KillExempt
import Definitions.hex_2c.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_HpSpec
import Definitions.hex_e3.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_UnipBlocks
import Definitions.hex_fe.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_TypeFin
import Definitions.hex_39.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_SecCrit
import Definitions.hex_38.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_ChebyshevNormEstimates_RepsRight
import Theorems.hex_fc.hex_e5.Thm_GroundTheory_Automorphic_AutomorphicForm_finEmb_mem_maxCompact
import Theorems.hex_ff.hex_22.Thm_GroundTheory_Automorphic_MultiplicityOne_finProj_of_mem
import Theorems.hex_71.hex_28.Thm_GroundTheory_Automorphic_Reduction_maxCompact_le_normOneGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial Filter Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Ci PositivityTheory.Rg.Fx
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Adel PositivityTheory.Rg.Tf.IntegralApplyAeEq UpperTheory.V.Z.IntegralApplyAeEq UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.FinA
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
local notation "pf" => MultiplicityOne.finProj K n
namespace UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.FinA
theorem _root_.solution {k : AdelicGLn.FiniteAdelicGL K n} (hk : k ∈ AdelicGLn.integralFiniteGL K n) :
    ((pf k : G1 K n) : AdelicGLn.AdelicGL K n) = finEmb K n k := by
  rw [MultiplicityOne.finProj_of_mem (maxCompact_le_normOneGL (finEmb_mem_maxCompact hk))]
end UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.FinA
