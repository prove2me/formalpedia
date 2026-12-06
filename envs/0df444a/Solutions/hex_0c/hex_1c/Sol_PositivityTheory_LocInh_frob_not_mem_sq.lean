-- Prove2me | solution 1 for PositivityTheory.LocInh.frob_not_mem_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:52:16.344482+00:00
-- url     : https://prove2.me/submissions/4ae67cc5-0ab2-4e48-b9c6-c219b0f7090f

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius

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
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] {t : R} (ht : Irreducible t) :
    t ∉ Ideal.span {t} ^ 2 := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  rintro ⟨c, hc⟩
  have h : t * (t * c) = t * 1 := by rw [mul_one, ← mul_assoc, ← sq, ← hc]
  exact ht.not_isUnit (IsUnit.of_mul_eq_one _ (mul_left_cancel₀ ht.ne_zero h))
end PositivityTheory.LocInh
