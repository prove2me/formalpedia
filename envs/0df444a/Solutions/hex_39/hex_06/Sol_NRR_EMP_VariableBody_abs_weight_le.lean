-- Prove2me | solution 1 for NRR.EMP.VariableBody.abs_weight_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:38:21.152495+00:00
-- url     : https://prove2.me/submissions/062b7e5e-53af-485e-b645-c1b3219948d4

import Mathlib
import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Definitions.hex_92.hex_ef.Def_NRR_EMP_VariableBody_CompactSiteFamily
import Definitions.hex_a3.hex_59.Def_NRR_EMP_PowerCellPositiveArea
import Definitions.hex_15.hex_8a.Def_NRR_EMP_VariableBody_WeightBounds
import Theorems.hex_91.hex_d5.Thm_NRR_EMP_VariableBody_cast_mul_eq_sum_sub
import Theorems.hex_e1.hex_ca.Thm_NRR_EMP_VariableBody_abs_weight_sub_le

set_option autoImplicit true
open NRR NRR.Geometry NRR.PowerDiagram
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
namespace NRR.EMP.VariableBody
theorem _root_.solution
    (sites : SiteFamily X n)
    (hA : 0 < A) (hn : 0 < n)
    {C : BodySpace K A} {x : X} {w : Fin n → ℝ}
    (hw : IsNormalizedEqualAreaWeight hA C (sites x) w)
    (i : Fin n) :
    |w i| ≤ weightBound K sites := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsum : ∑ j, w j = 0 := hw.2
  have key : (n : ℝ) * w i = ∑ j, (w i - w j) := cast_mul_eq_sum_sub hsum i
  have hbound : |(n : ℝ) * w i| ≤ (n : ℝ) * weightBound K sites := by
    rw [key]
    calc |∑ j, (w i - w j)| ≤ ∑ j, |w i - w j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, weightBound K sites :=
        Finset.sum_le_sum (fun j _ => abs_weight_sub_le sites hA hn hw.1 i j)
      _ = (n : ℝ) * weightBound K sites := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : (n : ℝ) * |w i| ≤ (n : ℝ) * weightBound K sites := by
    rwa [abs_mul, abs_of_nonneg hn'.le] at hbound
  exact le_of_mul_le_mul_left h2 hn'
end NRR.EMP.VariableBody
