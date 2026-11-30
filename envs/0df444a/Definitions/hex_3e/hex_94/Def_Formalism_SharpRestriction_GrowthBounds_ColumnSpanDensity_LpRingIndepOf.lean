-- Prove2me | Definitions.hex_3e.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LpRingIndepOf
-- name    : Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LpRingIndepOf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T22:57:43.638222+00:00
-- url     : https://prove2.me/theorems/3e949d00-8bee-51ab-99dc-45b7b9b36c64
-- title:
--   Lp Ring Indep Of
-- statement:
--   Definitions and structural lemmas for Lp Ring Indep Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/LpRingIndepOf.lean

import Definitions.hex_7d.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_HLepolyTr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
def RestOIso : Prop :=
  ∀ (p n' : ℕ) (R₁ R₂ : RS p n') (φW : R₁.W ≃+* R₂.W),
    ∃ φO : R₁.O ≃+* R₂.O, (∀ x, φO (R₁.jO x) = R₂.jO (φW x)) ∧ φO R₁.w = R₂.w
end Formalism.MainNotions.flipOneThree.Pf
end


