-- Prove2me | Definitions.hex_41.hex_c4.Def_Development_AutomorphicArithmetic_BlochKatoExtensions_FundamentalExactSequenceContinuityAllTheories
-- name    : Development_AutomorphicArithmetic_BlochKatoExtensions_FundamentalExactSequenceContinuityAllTheories
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T07:04:46.18441+00:00
-- url     : https://prove2.me/theorems/41c43870-5886-4717-8c8d-182ab31c6374
-- title:
--   Fundamental Exact Sequence Continuity All Theories
-- statement:
--   Definitions and structural lemmas for Fundamental Exact Sequence Continuity All Theories, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/BlochKatoExtensions/FundamentalExactSequenceContinuityAllTheories.lean

import Mathlib
import Definitions.hex_cd.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChainLength
import Definitions.hex_87.hex_2e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SimpLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S.Loc
namespace UpperTheory.Prune
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {sig : E →ₐ[F] E}
  {p : HeightOneSpectrum (𝓞 F)}
end UpperTheory.Prune


