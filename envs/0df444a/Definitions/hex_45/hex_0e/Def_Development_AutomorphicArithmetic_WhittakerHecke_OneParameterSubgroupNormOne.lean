-- Prove2me | Definitions.hex_45.hex_0e.Def_Development_AutomorphicArithmetic_WhittakerHecke_OneParameterSubgroupNormOne
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_OneParameterSubgroupNormOne
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T00:49:41.841031+00:00
-- url     : https://prove2.me/theorems/450ee59f-c253-5e8f-a5da-7a0cc788daaa
-- title:
--   One Parameter Subgroup Norm One
-- statement:
--   Definitions and structural lemmas for One Parameter Subgroup Norm One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/OneParameterSubgroupNormOne.lean

import Definitions.hex_9d.hex_b7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CapRDefs
import Definitions.hex_39.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_OneParam
import Definitions.hex_0e.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_SplitEq
import Definitions.hex_30.hex_d7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MovedPointDeterminant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace UpperTheory.ConvolutionTheory.BW
section
open GroundTheory.Global
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end


