-- Prove2me | Definitions.hex_8f.hex_64.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_HopOloc
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_HopOloc
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T01:56:42.336555+00:00
-- url     : https://prove2.me/theorems/8f64b139-dc48-54b6-9ba2-879774199548
-- title:
--   Hop Oloc
-- statement:
--   Definitions and structural lemmas for Hop Oloc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PowerSumTraces/HopOloc.lean

import Definitions.hex_6a.hex_44.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_SummandFactor
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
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
open scoped InnerProductSpace
namespace UpperTheory.ConvolutionTheory.C.HopfExpansion
section
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
end
end UpperTheory.ConvolutionTheory.C.HopfExpansion


