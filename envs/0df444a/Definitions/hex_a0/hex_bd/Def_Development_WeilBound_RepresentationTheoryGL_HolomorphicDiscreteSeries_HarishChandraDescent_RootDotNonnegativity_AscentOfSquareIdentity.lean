-- Prove2me | Definitions.hex_a0.hex_bd.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_RootDotNonnegativity_AscentOfSquareIdentity
-- name    : Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_RootDotNonnegativity_AscentOfSquareIdentity
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:25:18.56074+00:00
-- url     : https://prove2.me/theorems/a0bd5c3d-c971-59b5-b8a5-e53ac9190fc1
-- title:
--   Ascent Of Square Identity
-- statement:
--   Definitions and structural lemmas for Ascent Of Square Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/RootDotNonnegativity/AscentOfSquareIdentity.lean

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped InnerProductSpace
namespace PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
namespace AscentPotential
variable {n : ℕ} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
def pot (ω : Fin n → ℝ) : ℝ := ∑ c : Fin n, ((c : ℕ) : ℝ) * ω c
end AscentPotential
end PositivityTheory.RgHe3


