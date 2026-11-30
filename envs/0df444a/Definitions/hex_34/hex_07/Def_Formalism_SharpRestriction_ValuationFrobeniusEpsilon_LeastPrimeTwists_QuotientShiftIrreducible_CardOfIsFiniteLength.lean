-- Prove2me | Definitions.hex_34.hex_07.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_CardOfIsFiniteLength
-- name    : Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_CardOfIsFiniteLength
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T10:41:41.639527+00:00
-- url     : https://prove2.me/theorems/34077c50-7d71-43d5-84e5-eaf87d0f9dfb
-- title:
--   Card Of Is Finite Length
-- statement:
--   Definitions and structural lemmas for Card Of Is Finite Length, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/CardOfIsFiniteLength.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.MainNotions.V.Pf.V2
open IsLocalRing
section Exact
variable {O : Type*} [CommRing O]
  {A B C : Type*} [AddCommGroup A] [Module O A] [AddCommGroup B] [Module O B]
  [AddCommGroup C] [Module O C]
end Exact
section Card
variable {O : Type*} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)]
end Card
section Hom
variable {O : Type*} [CommRing O] [IsLocalRing O]
  {Q : Type*} [AddCommGroup Q] [Module O Q]
end Hom
section Socle
variable {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O]
end Socle
end Formalism.MainNotions.V.Pf.V2


