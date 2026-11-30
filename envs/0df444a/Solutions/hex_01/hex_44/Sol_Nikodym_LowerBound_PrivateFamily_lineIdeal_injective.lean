-- Prove2me | solution 1 for Nikodym.LowerBound.PrivateFamily.lineIdeal_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:58:33.896663+00:00
-- url     : https://prove2.me/submissions/d37ef902-9464-4c22-a9b1-272c820f4996

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Theorems.hex_68.hex_df.Thm_Nikodym_LowerBound_PrivateFamily_lineIdeal_ne

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.PrivateFamily
variable {F : Type*} [Field F] {E : Type*} [Fintype E] (P : PrivateFamily F d E)
variable [Algebra F K]
namespace Nikodym.LowerBound.PrivateFamily
theorem _root_.solution : Function.Injective (P.lineIdeal (K := K)) := by
  intro e f h
  by_contra hef
  exact P.lineIdeal_ne hef h
end Nikodym.LowerBound.PrivateFamily
