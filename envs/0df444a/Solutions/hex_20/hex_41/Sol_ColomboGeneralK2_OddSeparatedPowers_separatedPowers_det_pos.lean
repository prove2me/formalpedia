-- Prove2me | solution 1 for ColomboGeneralK2.OddSeparatedPowers.separatedPowers_det_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:25:28.673588+00:00
-- url     : https://prove2.me/submissions/9774d0f5-1b9d-4db6-be88-689cd9a11d00

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Definitions.hex_71.hex_20.Def_ColomboGeneralK2_OddSeparatedPowers
import Theorems.hex_1c.hex_ff.Thm_ColomboGeneralK2_OddSeparatedPowers_separatedPowerMatrix_det_pos

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open Polynomial
open ColomboGeneralK2 ColomboGeneralK2.OddSeparatedPowers
noncomputable section
namespace ColomboGeneralK2.OddSeparatedPowers
theorem _root_.solution {m r : Nat} {y z : Fin m → ℝ}
    (hy : StrictMono y) (hz : StrictMono z) (hyz : ∀ i j, y i < z j)
    (hmr : m - 1 ≤ r) :
    0 < (Matrix.of fun i j ↦ (z j - y i) ^ r : Matrix (Fin m) (Fin m) ℝ).det := by
  exact separatedPowerMatrix_det_pos hy hz hyz hmr
end ColomboGeneralK2.OddSeparatedPowers
