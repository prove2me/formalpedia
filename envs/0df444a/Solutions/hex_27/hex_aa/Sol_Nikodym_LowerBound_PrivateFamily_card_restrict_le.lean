-- Prove2me | solution 1 for Nikodym.LowerBound.PrivateFamily.card_restrict_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:03:58.106232+00:00
-- url     : https://prove2.me/submissions/c0d07475-6a9e-4c8f-933e-ce2e1650b009

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.PrivateFamily
variable {F : Type*} [Field F] {E : Type*} [Fintype E] (P : PrivateFamily F d E)
namespace Nikodym.LowerBound.PrivateFamily
theorem _root_.solution (s : Finset E) : Fintype.card s ≤ Fintype.card E := by
  rw [Fintype.card_coe]
  exact card_le_univ s
end Nikodym.LowerBound.PrivateFamily
