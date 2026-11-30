-- Prove2me | Definitions.hex_5a.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_AdjKill
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_AdjKill
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T12:03:28.116342+00:00
-- url     : https://prove2.me/theorems/5a38d1e5-f451-4df7-be97-bb1fb76c6cb9
-- title:
--   Adj Kill
-- statement:
--   Definitions and structural lemmas for Adj Kill, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/OddResidueBounds/AdjKill.lean

import Definitions.hex_21.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ZeroMemUnrHom
import Definitions.hex_e5.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_AlgebraMapSignedInvolutionQuotientDetMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5 UpperTheory.V.Odd


