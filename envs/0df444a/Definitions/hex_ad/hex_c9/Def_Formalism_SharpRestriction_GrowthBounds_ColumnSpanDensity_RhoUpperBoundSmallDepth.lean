-- Prove2me | Definitions.hex_ad.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoUpperBoundSmallDepth
-- name    : Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoUpperBoundSmallDepth
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:29:02.346772+00:00
-- url     : https://prove2.me/theorems/adc902be-5210-507e-ba39-d88ec28cb8b4
-- title:
--   Rho Upper Bound Small Depth
-- statement:
--   Definitions and structural lemmas for Rho Upper Bound Small Depth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RhoUpperBoundSmallDepth.lean

import Definitions.hex_c0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MapMDetUnit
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems
section Fam
variable {p n' : ℕ} (R : RS p n') {k : ℕ}
abbrev RS.res : R.W →+* (R.W ⧸ Ideal.span {(p : R.W)}) := Ideal.Quotient.mk _
def phi (c : Fin k → R.W ⧸ Ideal.span {(p : R.W)}) (w : Fin k → R.W) : R.W ⧸ Ideal.span {(p : R.W)} :=
  ∑ l, c l * R.res (w l)
def VT (j : Fin k) (a : Fin k → R.W) : Matrix (Fin k) (Fin k) R.W :=
  (1 : Matrix (Fin k) (Fin k) R.W).updateRow j fun i => if i = j then 1 else -a i
end Fam
end Formalism.MainNotions.flipOneThree.Pf
end


