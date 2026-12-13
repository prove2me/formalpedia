-- Prove2me | solution 2 for FourierJacobi.Analysis.i0NegativeRowEquiv_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:16.432541+00:00
-- url     : https://prove2.me/submissions/5f61a53e-2de9-46dd-a25c-5f576175ba6b

import Definitions.hex_ee.hex_35.Def_FourierJacobi_Algebra_RegionSum
import Definitions.hex_02.hex_be.Def_FourierJacobi_Valuations_Cartan
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Definitions.hex_56.hex_31.Def_FourierJacobi_Analysis_ValuationSeries
set_option autoImplicit false
noncomputable section
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Valuations
set_option maxHeartbeats 2000000
theorem solution (tail : Bool) (n : ℕ × ℕ × ℕ) :
    (i0NegativeRowEquiv tail n).val = (-(n.1 : ℤ) - 1, (n.2.1 : ℤ),
      if tail then -(n.2.2 : ℤ) - 1 else (n.2.2 : ℤ)) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
