-- Prove2me | solution 1 for PositivityTheory.LocInh.fund_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:59:53.084064+00:00
-- url     : https://prove2.me/submissions/7866af83-6fcd-4df7-91be-22c602a1cc9c

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Definitions.hex_49.hex_3c.Def_GroundTheory_PAdicHodge_FundamentalSeqFixed
import Definitions.hex_3f.hex_f7.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FundIotaTANeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace PositivityTheory.LocInh
theorem _root_.solution {A C R Q : Type} [CommRing A] [CommRing C] [CommRing R] [IsDomain R] [Field Q]
    {k : A →+* C} {i : A →+* R} {I : C →+* R} (hI : ∀ x, I (k x) = i x) {r : Q →+* C}
    {s : Q →+* R} (hr : ∀ q, I (r q) = s q) {p m n : ℕ} (hp : (p : Q) ≠ 0) {t y : A}
    (ht : i t ≠ 0) {z : R} (h : i y = i (p : A) ^ m * i t ^ n * z) {q : Q}
    (hq : k y = r q * k t ^ n) : z = s (q / (p : Q) ^ m) := by
  have h1 := congrArg I hq
  rw [map_mul, map_pow, hI, hI, hr, h, map_natCast, mul_right_comm] at h1
  have h2 := mul_right_cancel₀ (pow_ne_zero n ht) h1
  have h3 : s (((p : Q) ^ m)⁻¹) * (p : R) ^ m = 1 := by
    rw [← map_natCast s, ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero m hp), map_one]
  rw [div_eq_inv_mul, map_mul, ← h2, ← mul_assoc, h3, one_mul]
end PositivityTheory.LocInh
