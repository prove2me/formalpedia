-- Prove2me | Definitions.hex_72.hex_db.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_FiniteAdelicEstimates_BadFinite
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_FiniteAdelicEstimates_BadFinite
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T02:21:39.458152+00:00
-- url     : https://prove2.me/theorems/72db5912-43ab-58f3-9df9-984541fecb23
-- title:
--   Bad Finite
-- statement:
--   Definitions and structural lemmas for Bad Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/EndomorphismSlices/FiniteAdelicEstimates/BadFinite.lean

import Definitions.hex_38.hex_86.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_CuspReadPTrue
import Definitions.hex_6c.hex_20.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_FiniteAdelicEstimates_ReadOne
import Definitions.hex_02.hex_a0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_FiniteAdelicEstimates_ValLim
import Definitions.hex_be.hex_7c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_FiniteAdelicEstimates_InfLimit
import Definitions.hex_51.hex_98.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_FiniteAdelicEstimates_KgFacts
import Definitions.hex_d6.hex_49.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_FiniteAdelicEstimates_SatCard
import Definitions.hex_8a.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_Places
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.Desc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf TypeB TypeH)
open UpperTheory.V.Z.Tf.GlobalTraceComparison
open UpperTheory.V.Af.Bc (cPl)
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
namespace UpperTheory.Zero.ConvolutionTheory.EB
attribute [local instance] borelG borelF borelA borelH
end UpperTheory.Zero.ConvolutionTheory.EB


