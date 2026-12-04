-- Prove2me | Definitions.hex_ae.hex_c9.Def_Development_AutomorphicArithmetic_AdelicQuotients_ExistsClosedEmbeddingNormOneAdelicGLBaseChange
-- name    : Development_AutomorphicArithmetic_AdelicQuotients_ExistsClosedEmbeddingNormOneAdelicGLBaseChange
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T01:51:06.260868+00:00
-- url     : https://prove2.me/theorems/aec96dcc-cf4d-5fd3-a4e7-c9a6ab96a22b
-- title:
--   Exists Closed Embedding Norm One Adelic GLBase Change
-- statement:
--   Definitions and structural lemmas for Exists Closed Embedding Norm One Adelic GLBase Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/ExistsClosedEmbeddingNormOneAdelicGLBaseChange.lean

import Definitions.hex_b6.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_EllipticityFromProductFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Polynomial
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Global GroundTheory.Global.SemiLocal
open GroundTheory.Global.AdeleBaseChange
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.Tf.Geo
open scoped ENNReal NumberField.AdeleRing TensorProduct


