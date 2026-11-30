-- Prove2me | solution 1 for SumsDifferences.GridClosedForm.Z_succ_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:22:15.626362+00:00
-- url     : https://prove2.me/submissions/b2549ae3-a103-43da-96f9-54a2e16322e5

module
public import Mathlib
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
public import Theorems.hex_a9.hex_2a.Thm_SumsDifferences_GridClosedForm_B_nonneg
public import Theorems.hex_40.hex_b9.Thm_SumsDifferences_GridClosedForm_B_split

set_option autoImplicit true
@[expose] public section
public section
open Real
open SumsDifferences
open SumsDifferences.GridClosedForm
namespace SumsDifferences.GridClosedForm
theorem _root_.solution (k : ℕ) : Z (k + 1) ≤ Z k := by
  have := B_split 1 k
  have := B_nonneg 2 k
  unfold Z; linarith
end SumsDifferences.GridClosedForm
