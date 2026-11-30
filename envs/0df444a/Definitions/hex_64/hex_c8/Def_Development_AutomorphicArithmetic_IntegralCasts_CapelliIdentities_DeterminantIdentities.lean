-- Prove2me | Definitions.hex_64.hex_c8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DeterminantIdentities
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DeterminantIdentities
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T11:34:29.925976+00:00
-- url     : https://prove2.me/theorems/64c8bcac-e6ec-5d14-9323-35d2ba24cf63
-- title:
--   Determinant Identities
-- statement:
--   Definitions and structural lemmas for Determinant Identities, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/DeterminantIdentities.lean

import Mathlib
import Definitions.hex_76.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_RepAlg
import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial UpperTheory.V.W
namespace UpperTheory.Reformulated.B.DeterminantIdentities
noncomputable def gen (B : Type) {G : Type} [CommRing B] (s : Finset G) :
    MonoidAlgebra (MvPolynomial G B) G := ∑ g ∈ s, MonoidAlgebra.single g (MvPolynomial.X g)
end UpperTheory.Reformulated.B.DeterminantIdentities


