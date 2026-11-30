-- Prove2me | solution 1 for LateralTheory.KummerTheory.lex_cast_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:36:36.047975+00:00
-- url     : https://prove2.me/submissions/03ce80bd-b1dd-4752-b2b0-3f4f2d50d56a

import Definitions.hex_24.hex_9a.Def_Development_EtaleCohomology_KummerTheory_LimitPf
import Definitions.hex_0e.hex_10.Def_Development_EtaleCohomology_KummerTheory_LimExtHlPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory
namespace LateralTheory.KummerTheory
theorem _root_.solution {q : ℕ} {E : Spc} {n i n' i' : ℤ} (hn : n = n') (hi : i = i') (x y : Ht q E n i) :
    Ht.cast hn hi (x + y) = Ht.cast hn hi x + Ht.cast hn hi y := by
  subst hn hi; rfl
end LateralTheory.KummerTheory
