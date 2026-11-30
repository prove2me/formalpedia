-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LGenK.cj_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:44:25.82555+00:00
-- url     : https://prove2.me/submissions/74ef2a0e-6b7b-4318-8495-125b1db05f82

import Mathlib
import Definitions.hex_b2.hex_b2.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LGenKA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LGenK
open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]
variable {R : Type} [CommRing R] (s : R →+* R)
namespace PositivityTheory.Rg.Rsw.L.LGenK
theorem _root_.solution {m p : Type} (M N : Matrix m p R) : cj s (M - N) = cj s M - cj s N := by
  ext i j; simp [cj]
end PositivityTheory.Rg.Rsw.L.LGenK
