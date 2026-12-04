-- Prove2me | Definitions.hex_bb.hex_5d.Def_Development_AutomorphicArithmetic_AdelicQuotients_AdeleBaseChangeLocalIsClosedEmbedding
-- name    : Development_AutomorphicArithmetic_AdelicQuotients_AdeleBaseChangeLocalIsClosedEmbedding
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T02:18:10.809589+00:00
-- url     : https://prove2.me/theorems/bb5de93a-8b3b-59b6-8876-cece38bff41a
-- title:
--   Adele Base Change Local Is Closed Embedding
-- statement:
--   Definitions and structural lemmas for Adele Base Change Local Is Closed Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/AdeleBaseChangeLocalIsClosedEmbedding.lean

import Definitions.hex_5b.hex_f8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_SelmerRankBoundLaurent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory.G UpperTheory.ConvolutionTheory.T4
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.Global.SemiLocal Topology Filter
section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end


