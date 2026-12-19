-- Prove2me | Definitions.hex_2b.hex_98.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_ContinuousLev
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_ContinuousLev
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T00:51:33.064835+00:00
-- url     : https://prove2.me/theorems/2b984e35-1fca-538c-8fbf-539eafd1bce9
-- title:
--   Continuous Lev
-- statement:
--   Definitions and structural lemmas for Continuous Lev, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/ContinuousLev.lean

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_cc.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_BlockEmbeddingFiniteAdelicGLCompatContinuous
import Definitions.hex_44.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_HeightBlockEmbeddingLe
import Definitions.hex_d7.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ContinuousConstantTerm
import Definitions.hex_b0.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ConstantTermLeviRationalLeftInvariant
import Definitions.hex_7e.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_HasModerateGrowthConstantTerm
import Definitions.hex_83.hex_c1.Def_Development_AutomorphicArithmetic_WhittakerHecke_BlockDiagonalEqLeviEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open PositivityTheory.Rg.Tf.Core (qht)
namespace UpperTheory.ConvolutionTheory.BW.Pair
variable {E : Type} [Field E] [NumberField E] {r s : ℕ}
end UpperTheory.ConvolutionTheory.BW.Pair


