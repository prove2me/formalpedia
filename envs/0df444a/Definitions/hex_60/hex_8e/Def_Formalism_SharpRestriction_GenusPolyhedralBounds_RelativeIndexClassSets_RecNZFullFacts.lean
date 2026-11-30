-- Prove2me | Definitions.hex_60.hex_8e.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_RecNZFullFacts
-- name    : Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_RecNZFullFacts
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T19:26:41.219872+00:00
-- url     : https://prove2.me/theorems/608e85c0-7803-5c6f-a7d2-3ea5ab4428a6
-- title:
--   Rec NZFull Facts
-- statement:
--   Definitions and structural lemmas for Rec NZFull Facts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/RecNZFullFacts.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.MainNotions.Gaps.RN
def LenBaseChangeDVR : Prop :=
  ∀ (A O : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (f : A →+* O), IsLocalHom f → Function.Injective f →
    ∀ (ϖ : A), Irreducible ϖ → ∀ (ι : Type) [Fintype ι] (N : Submodule A (ι → A)),
      Module.length O ((ι → O) ⧸ Submodule.span O ((fun x : ι → A => f ∘ x) '' (N : Set (ι → A)))) =
        ((IsDiscreteValuationRing.addVal O (f ϖ)).toNat : ℕ∞) * Module.length A ((ι → A) ⧸ N)
end Formalism.MainNotions.Gaps.RN


