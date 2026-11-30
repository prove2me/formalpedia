-- Prove2me | solution 1 for tendsto_int_tail
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:40:00.942625+00:00
-- url     : https://prove2.me/submissions/56454dd5-4132-40e2-a953-1cb86662aa74

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution :
    Tendsto (fun N : ℕ => ∑' m : ℤ, if N < m.natAbs then 1 / (m : ℝ) ^ 2 else 0) atTop (𝓝 0) := by
  have h := (tendsto_tsum_compl_atTop_zero (fun m : ℤ => 1 / (m : ℝ) ^ 2)).comp
    (Finset.tendsto_Icc_neg_atTop_atTop.comp tendsto_natCast_atTop_atTop)
  refine h.congr fun N => ?_
  simp only [Function.comp_apply]
  refine (tsum_subtype ({x | x ∉ Finset.Icc (-(N : ℤ)) N} : Set ℤ)
    (fun m : ℤ => 1 / (m : ℝ) ^ 2)).trans ?_
  congr 1
  funext m
  simp only [Set.indicator, Set.mem_setOf_eq, Finset.mem_Icc]
  congr 1
  apply propext
  omega
