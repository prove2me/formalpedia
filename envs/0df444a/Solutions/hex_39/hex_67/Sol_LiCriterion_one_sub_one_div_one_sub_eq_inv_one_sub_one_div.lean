-- Prove2me | solution 1 for LiCriterion.one_sub_one_div_one_sub_eq_inv_one_sub_one_div
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T18:12:42.317785+00:00
-- url     : https://prove2.me/submissions/dee24b5a-3ef9-451b-8252-e8129f98b296

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Basic
import Definitions.hex_0d.hex_85.Def_Lc_LiCriterion_GenusOne

set_option autoImplicit false
open scoped BigOperators
open LiCriterion
noncomputable section
namespace LiCriterion
theorem _root_.solution {z : ℂ} (hz : z ≠ 0) (hz1 : z ≠ 1) :
    (1 : ℂ) - (1 : ℂ) / (1 - z) = ((1 : ℂ) - (1 : ℂ) / z)⁻¹ := by
  have h1z : (1 - z) ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
  field_simp [hz, h1z]
  ring
end LiCriterion
