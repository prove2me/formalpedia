-- Prove2me | solution 1 for GlobalTheory.PsChar.isPsChar_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:21:46.421198+00:00
-- url     : https://prove2.me/submissions/5433a0af-a475-4439-9539-b54b819ae6e3

import Mathlib
import Definitions.hex_ae.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPsCharOne
import Definitions.hex_b8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetSuccEqSubSumUpdateRow
import Theorems.hex_92.hex_c9.Thm_GlobalTheory_PsChar_alt_trace_eq_sum_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PsChar
open Matrix
namespace GlobalTheory.PsChar
theorem _root_.solution (M A : Type) [Monoid M] [CommRing A] (n : ℕ) (r : M →* Matrix (Fin n) (Fin n) A) :
    IsPsChar n (fun g => (r g).trace) where
  one := by simp
  comm x y := by simp only [map_mul]; exact Matrix.trace_mul_comm _ _
  alt_eq_zero x := by
    rw [alt_trace_eq_sum_det]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨b, b', hne, hb⟩ := Fintype.exists_ne_map_eq_of_card_lt i (by simp)
    exact Matrix.det_zero_of_column_eq hne (fun a => by simp [hb])
end GlobalTheory.PsChar
