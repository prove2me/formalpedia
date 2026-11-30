-- Prove2me | solution 1 for GlobalTheory.KummerEisensteinGalois.UnitPieceMu.isUnit_natCast_of_not_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:09:05.386642+00:00
-- url     : https://prove2.me/submissions/fbb22b7f-a1c0-4e1d-b9da-5e33cb86589a

import Mathlib
import Definitions.hex_cf.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DropConst
import Definitions.hex_8e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveCharacterEntrySumEisensteinProduct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.UnitPiece Finset
open GlobalTheory GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.UnitPieceMu
variable {K : Type} [Field K] [CharZero K]
namespace GlobalTheory.KummerEisensteinGalois.UnitPieceMu
theorem _root_.solution (p m N : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) : IsUnit (N : ZMod (p ^ m)) := by
  have hp : p.Prime := Fact.out
  rw [ZMod.isUnit_iff_coprime]
  exact (hp.coprime_iff_not_dvd.mpr hpN).symm.pow_right m
end GlobalTheory.KummerEisensteinGalois.UnitPieceMu
