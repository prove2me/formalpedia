-- Prove2me | Definitions.hex_d5.hex_d2.Def_Development_AutomorphicArithmetic_WhittakerHecke_IntegrableConstantTermLeviEmbeddingMulConjCuspFo
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_IntegrableConstantTermLeviEmbeddingMulConjCuspFo
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T01:00:22.976637+00:00
-- url     : https://prove2.me/theorems/d5d2144d-8dbd-55c8-915f-50f3f79e795e
-- title:
--   Integrable Constant Term Levi Embedding Mul Conj Cusp Fo
-- statement:
--   Definitions and structural lemmas for Integrable Constant Term Levi Embedding Mul Conj Cusp Fo, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/IntegrableConstantTermLeviEmbeddingMulConjCuspFo.lean

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_45.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CuspidalSupport_HkSum
import Definitions.hex_2f.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_UmgOps
import Definitions.hex_a9.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_CuspUmg
import Definitions.hex_e1.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_RapidDecay
import Definitions.hex_96.hex_ed.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_GoodSmul
import Definitions.hex_d7.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ContinuousConstantTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin GlobalTheory.LFun Formalism.UG Formalism.UG.P
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace UpperTheory.ConvolutionTheory.BW
section
open GroundTheory.Automorphic.AutomorphicForm
variable {E : Type} [Field E] [NumberField E] {r s : ℕ}
end


