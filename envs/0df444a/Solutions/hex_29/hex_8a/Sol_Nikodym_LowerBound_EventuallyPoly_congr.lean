-- Prove2me | solution 1 for Nikodym.LowerBound.EventuallyPoly.congr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:16:02.614051+00:00
-- url     : https://prove2.me/submissions/3214cc32-251b-4611-8bd3-79381e437281

import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Theorems.hex_3b.hex_7b.Thm_Nikodym_LowerBound_LineIn_mono


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset Polynomial Filter
open Nikodym.LowerBound.EventuallyPoly
namespace Nikodym.LowerBound.EventuallyPoly
theorem _root_.solution {h h' : ℕ → ℚ} (hh : EventuallyPoly h) (heq : ∀ᶠ t : ℕ in atTop, h t = h' t) :
    EventuallyPoly h' := by
  obtain ⟨p, hp⟩ := hh
  exact ⟨p, (heq.and hp).mono fun t ht ↦ ht.1.symm.trans ht.2⟩
end Nikodym.LowerBound.EventuallyPoly
