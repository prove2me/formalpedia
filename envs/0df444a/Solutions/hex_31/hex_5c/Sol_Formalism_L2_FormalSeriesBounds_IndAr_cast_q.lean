-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.IndAr.cast_q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:55:36.824752+00:00
-- url     : https://prove2.me/submissions/e9db11e5-3f29-4afa-93c7-8d307f020028

import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.IndAr
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {d : ℕ} [NeZero d]
namespace Formalism.L2.FormalSeriesBounds.IndAr
theorem _root_.solution : ((V.l ^ d - 1 : ℕ) : C) = (V.l : C) ^ d - 1 := by
  rw [Nat.cast_sub (Nat.one_le_pow _ _ V.l_prime.pos), Nat.cast_pow, Nat.cast_one]
end Formalism.L2.FormalSeriesBounds.IndAr
