-- Prove2me | Definitions.hex_20.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwQDist
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_TwQDist
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T15:35:26.33605+00:00
-- url     : https://prove2.me/theorems/20f227c9-879e-5f6f-a14e-86f8fb64a4a7
-- title:
--   Tw QDist
-- statement:
--   Definitions and structural lemmas for Tw QDist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/TwQDist.lean

import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain
namespace Formalism.MainNotions
def QDistinct (D : D7) (Q : Finset (PlE D.host)) : Prop :=
  ∀ P ∈ Q, ∀ P' ∈ Q, P.asIdeal.comap (algebraMap ℤ (𝓞 D.host.E)) = P'.asIdeal.comap (algebraMap ℤ (𝓞 D.host.E)) →
    P' = P ∨ IsConjPl D.host P P'
def QDistinctAt (D : D7) (C : NChoice D) : Prop :=
  ∀ w, D.what₂.muAt w ≠ D.what₂.mu0 → QDistinct D (C.Q w)
end Formalism.MainNotions


