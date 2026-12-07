-- Prove2me | solution 2 for ColomboGeneralK2.Odd.pairWedge_betaColumns
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:19:56.046499+00:00
-- url     : https://prove2.me/submissions/628d8972-4e2e-459d-a9a5-782209fa3e01

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open scoped BigOperators
noncomputable section
theorem solution {m : Nat} (r : Nat) (x : Fin (2 * m) → Real)
    (t : Real) (i j : Fin (2 * m)) :
    pairWedge (betaColumns r x) t i j = betaSkewKernel r x t i j := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
