-- Prove2me | solution 1 for GlobalTheory.Per.AinfComplete.pair_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:47:50.157158+00:00
-- url     : https://prove2.me/submissions/d883f103-01c8-4944-9568-daa02b9b307b

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_15.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NilpotentOfNotIsUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Per Ideal Finset
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.AinfComplete
variable {A : Type*} [CommRing A]
namespace GlobalTheory.Per.AinfComplete
theorem _root_.solution (p y : A) (n : ℕ) : span {p, y} ^ (2 * n) ≤ span {p ^ n, y ^ n} := by
  rw [span_insert, span_insert, ← span_singleton_pow, ← span_singleton_pow, two_mul]
  exact sup_pow_add_le_pow_sup_pow
end GlobalTheory.Per.AinfComplete
