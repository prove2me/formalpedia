-- Prove2me | Definitions.hex_e1.hex_43.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsCommonDenomOfIsCompactUnipotentTranslates
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_ExistsCommonDenomOfIsCompactUnipotentTranslates
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T01:00:02.057014+00:00
-- url     : https://prove2.me/theorems/e1430bae-8775-5037-a954-2ee6b5d4a096
-- title:
--   Exists Common Denom Of Is Compact Unipotent Translates
-- statement:
--   Definitions and structural lemmas for Exists Common Denom Of Is Compact Unipotent Translates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ExistsCommonDenomOfIsCompactUnipotentTranslates.lean

import Definitions.hex_d6.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_Entire
import Definitions.hex_9a.hex_84.Def_GroundTheory_AutomorphicForms_ReductionIdele
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)


