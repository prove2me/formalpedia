-- Prove2me | Definitions.hex_90.hex_c6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_CharIndep
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_CharIndep
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T02:13:53.186804+00:00
-- url     : https://prove2.me/theorems/90c6a52b-ced2-581f-b140-e4e0256c33d1
-- title:
--   Char Indep
-- statement:
--   Definitions and structural lemmas for Char Indep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PowerSumTraces/CharIndep.lean

import Definitions.hex_6a.hex_44.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_SummandFactor
import Definitions.hex_78.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportHfun
import Definitions.hex_1f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevOpMemFixed
import Definitions.hex_ba.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarIntegralNormalizedOpenCompactEqIntegralDiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Filter GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.CuspidalSpectrum GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets GlobalTheory.PRep Formalism.BasicNotions GlobalTheory.CuspRep GlobalTheory.SmGL UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C
noncomputable section
namespace UpperTheory.ConvolutionTheory.C.CharIndepProof
open GlobalTheory.OpTrace
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {V : Type} [AddCommGroup V] [Module ℂ V]
end UpperTheory.ConvolutionTheory.C.CharIndepProof


