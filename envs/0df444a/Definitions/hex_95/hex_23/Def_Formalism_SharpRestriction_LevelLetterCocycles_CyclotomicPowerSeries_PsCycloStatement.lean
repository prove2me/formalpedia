-- Prove2me | Definitions.hex_95.hex_23.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_PsCycloStatement
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_PsCycloStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T19:15:29.849346+00:00
-- url     : https://prove2.me/theorems/952365bb-2c79-5278-aff2-e05beb95e87e
-- title:
--   Ps Cyclo Statement
-- statement:
--   Definitions and structural lemmas for Ps Cyclo Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/PsCycloStatement.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace LevelStatements.Lv
open PowerSeries
def PsCycloStatement : Prop :=
  ∀ (O : Type) [CommRing O] (l : ℕ), l.Prime → ∀ (φ : PowerSeries O →ₐ[O] PowerSeries O),
    φ X = (1 + X) ^ l - 1 → ∀ (q : PowerSeries O) (w : (PowerSeries O)ˣ),
    q = (w : PowerSeries O) * (((Polynomial.cyclotomic l O).comp (Polynomial.X + 1) : Polynomial O) : PowerSeries O) →
    ∀ s : ℕ, ∃ w' : (PowerSeries O)ˣ, (⇑φ)^[s] q = (w' : PowerSeries O) *
      (((Polynomial.cyclotomic (l ^ (s + 1)) O).comp (Polynomial.X + 1) : Polynomial O) : PowerSeries O)
end LevelStatements.Lv


