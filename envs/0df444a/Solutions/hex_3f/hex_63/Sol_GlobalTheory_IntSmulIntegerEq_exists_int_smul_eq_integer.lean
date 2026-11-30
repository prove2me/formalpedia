-- Prove2me | solution 1 for GlobalTheory.IntSmulIntegerEq.exists_int_smul_eq_integer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:46:38.712131+00:00
-- url     : https://prove2.me/submissions/13ce7f0f-5757-4018-8f5f-3aac08184d09

import Mathlib
import Definitions.hex_8f.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntSmulEqInteger

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IntSmulIntegerEq
namespace GlobalTheory.IntSmulIntegerEq
theorem _root_.solution {E : Type} [Field E] [NumberField E] (c : E) :
    ∃ M : ℤ, M ≠ 0 ∧ ∃ a : NumberField.RingOfIntegers E,
      algebraMap (NumberField.RingOfIntegers E) E a = M • c := by
  have hQ : IsAlgebraic ℚ c := Algebra.IsAlgebraic.isAlgebraic c
  have hZ : IsAlgebraic ℤ c := (IsFractionRing.isAlgebraic_iff ℤ ℚ E).mpr hQ
  obtain ⟨M, hM, hint⟩ := hZ.exists_integral_multiple
  exact ⟨M, hM, ⟨M • c, hint⟩, rfl⟩
end GlobalTheory.IntSmulIntegerEq
