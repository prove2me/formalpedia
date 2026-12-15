-- Prove2me | solution 1 for YangMills.WilsonTransfer.finiteTransfer_positive_contractive
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T10:24:11.458686+00:00
-- url     : https://prove2.me/submissions/d1658631-5a98-4987-875e-103b7cb5309e

import Definitions.hex_23.hex_eb.Def_NormalizedFiniteTransfer_Defs
import Theorems.hex_45.hex_fd.Thm_YangMills_WilsonTransfer_quadraticForm_nonneg
import Theorems.hex_f8.hex_c0.Thm_YangMills_WilsonTransfer_quadraticForm_le_half_normSq
import Theorems.hex_4e.hex_82.Thm_YangMills_WilsonTransfer_tanh_nonneg_lt_one
open scoped BigOperators ComplexConjugate ComplexOrder
open Filter Topology Set MeasureTheory
open YangMills.WilsonTransfer

theorem solution {K : ℝ} (hK : 0 ≤ K) (x : Fin 2 → ℝ) :
    0 ≤ quadraticForm (Real.tanh K) x ∧
      quadraticForm (Real.tanh K) x ≤ (x 0^2 + x 1^2) / 2 := by
  obtain ⟨hq, hq1⟩ := tanh_nonneg_lt_one hK
  exact ⟨quadraticForm_nonneg hq x, quadraticForm_le_half_normSq hq hq1.le x⟩
