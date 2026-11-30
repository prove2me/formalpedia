-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PdTF.natCast_mul_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:26:20.863841+00:00
-- url     : https://prove2.me/submissions/2fe6863b-1b41-4962-ba7f-f3a77e40017f

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_de.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerStructureExists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PdTF
namespace GlobalTheory.CompanionTheory.PdTF
theorem _root_.solution {S : Type} [CommRing S] (hS : TF S) {n : ℕ} (hn : n ≠ 0) {a b : S}
    (e : (n : S) * a = (n : S) * b) : a = b := by
  have h0 : (n : S) * (a - b) = 0 := by rw [mul_sub, e, sub_self]
  have := (mem_nonZeroDivisors_iff.mp (hS n hn)).1 _ h0
  exact sub_eq_zero.mp this
end GlobalTheory.CompanionTheory.PdTF
