-- Prove2me | solution 1 for herglotzWave_finset_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:41:15.547256+00:00
-- url     : https://prove2.me/submissions/da061d6b-b076-4285-b378-914979a65815

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (k : ℝ) (s : Finset ℤ) (c : ℤ → ℂ) (a : ℤ → CircFun) (z : ℂ) :
    herglotzWave k (∑ n ∈ s, c n • a n) z = ∑ n ∈ s, c n * herglotzWave k (a n) z := by
  simp only [herglotzWave, herglotzDir, Finset.sum_mul, map_sum, smul_mul_assoc, map_smul,
    smul_eq_mul]
