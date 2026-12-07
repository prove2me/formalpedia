-- Prove2me | Definitions.hex_73.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ArchimedeanSchwartz_GenericFunctionalEquation_GenFE
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ArchimedeanSchwartz_GenericFunctionalEquation_GenFE
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:58:44.045955+00:00
-- url     : https://prove2.me/theorems/734bbea0-e73c-54d5-8da1-f8933d2dd546
-- title:
--   Gen FE
-- statement:
--   Definitions and structural lemmas for Gen FE, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ArchimedeanSchwartz/GenericFunctionalEquation/GenFE.lean

import Definitions.hex_4a.hex_ee.Def_GroundTheory_AutomorphicForms_GL2_GJStandardL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory NumberField.mixedEmbedding
open GroundTheory.Automorphic GroundTheory.Automorphic.GJStandardL GroundTheory.Automorphic.GodementJacquet GroundTheory.Automorphic.GLnLocal
open scoped SchwartzMap Classical
namespace UpperTheory.V.Z.Inf
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
end UpperTheory.V.Z.Inf


