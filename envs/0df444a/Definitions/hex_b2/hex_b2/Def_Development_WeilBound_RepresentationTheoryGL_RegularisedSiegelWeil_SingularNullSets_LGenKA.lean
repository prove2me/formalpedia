-- Prove2me | Definitions.hex_b2.hex_b2.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LGenKA
-- name    : Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LGenKA
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T10:42:55.853927+00:00
-- url     : https://prove2.me/theorems/b2b2d3f7-2281-59d6-9156-4296a0050efc
-- title:
--   LGen KA
-- statement:
--   Definitions and structural lemmas for LGen KA, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LGenKA.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace PositivityTheory.Rg.Rsw.L.LGenK
open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]
def cj {R : Type} [CommRing R] (s : R →+* R) {m p : Type} (M : Matrix m p R) : Matrix p m R := (M.map s)ᵀ
section Cj
variable {R : Type} [CommRing R] (s : R →+* R)
end Cj
end PositivityTheory.Rg.Rsw.L.LGenK


