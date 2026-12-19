-- Prove2me | Definitions.hex_16.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_GammaLaurentFactors_LocalEmbeddingNorms_RegroupBC
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_GammaLaurentFactors_LocalEmbeddingNorms_RegroupBC
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T01:27:13.881506+00:00
-- url     : https://prove2.me/theorems/16041958-681c-5bd5-8618-ef8d64cc2b2f
-- title:
--   Regroup BC
-- statement:
--   Definitions and structural lemmas for Regroup BC, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/GammaLaurentFactors/LocalEmbeddingNorms/RegroupBC.lean

import Definitions.hex_d9.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_GammaLaurentFactors_MatchIndOf
import Definitions.hex_e4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvOneSubBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial GlobalTheory.HenQ
open GroundTheory.Global.SemiLocal
namespace UpperTheory.V.Z.Gam
namespace BaseChangeLocalFactorRegrouping
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
end BaseChangeLocalFactorRegrouping
end UpperTheory.V.Z.Gam


