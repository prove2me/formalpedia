-- Prove2me | solution 1 for XiZeros.xi_ne_zero_at_trivial_points
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:45:54.957176+00:00
-- url     : https://prove2.me/submissions/52b37bfd-6bc1-42c1-aec9-db9226a3aef2

import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Definitions.hex_ad.hex_7c.Def_Lc_XiZeros

set_option autoImplicit false
open Complex
open scoped BigOperators
open XiZeros
namespace XiZeros
theorem _root_.solution :
    riemannXi 0 ≠ 0 ∧ riemannXi 1 ≠ 0 := by
  constructor
  · -- ξ(0) = (1/2) * 0 * (-1) * Λ₀(0) + (1/2) = (1/2) ≠ 0
    unfold riemannXi
    norm_num
  · -- ξ(1) = (1/2) * 1 * 0 * Λ₀(1) + (1/2) = (1/2) ≠ 0
    unfold riemannXi
    norm_num
end XiZeros
