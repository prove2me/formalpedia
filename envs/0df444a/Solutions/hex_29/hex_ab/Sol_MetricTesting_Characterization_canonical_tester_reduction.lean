-- Prove2me | solution 1 for MetricTesting.Characterization.canonical_tester_reduction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:08:38.367679+00:00
-- url     : https://prove2.me/submissions/c981df0b-1607-4e4e-ac40-f9481c6e168d

import Theorems.hex_76.hex_8d.Thm_MetricTesting_Characterization_simulated_rejection_eq
import Theorems.hex_82.hex_b7.Thm_MetricTesting_Characterization_canonical_rejection_le_submatrix

set_option autoImplicit false

open MetricTesting.Characterization

theorem solution (F : LocalData) (hP : TargetsNonempty F)
    (hext : Extendable F) (ε : ℝ) (hε : 0 < ε) (q n : ℕ)
    (hn : max F.k (2*q) ≤ n) (A : RandomTree F.values n)
    (hA : IsTester F ε q A) (D : Array F.values n) :
    simulatedRejection F A q (max F.k (2*q)) D = symmetrizedRejection F A q D ∧
    symmetrizedRejection F A q D ≤ submatrixRejection F (max F.k (2*q)) D :=
  ⟨simulated_rejection_eq F ε q n hn A hA D,
    canonical_rejection_le_submatrix F hext ε q n hn A hA D⟩
