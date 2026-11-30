-- Prove2me | solution 1 for BN.isCompact_l2Sphere
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:56:15.119746+00:00
-- url     : https://prove2.me/submissions/a60ba86d-c92a-4e9a-b0e7-704a7f35005e

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_50.hex_da.Def_BN_Spectral_Perron
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix Module.End Metric WithLp
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
namespace BN
theorem _root_.solution : IsCompact (l2Sphere : Set (n → ℝ)) := by
  have hc := (isCompact_sphere (0 : EuclideanSpace ℝ n) 1).image
    (EuclideanSpace.equiv n ℝ).continuous
  convert hc
  ext x
  constructor
  · intro hx
    refine ⟨toLp 2 x, ?_, rfl⟩
    rw [EuclideanSpace.sphere_zero_eq 1 (by exact zero_le_one), Set.mem_setOf]
    simpa [l2Sphere] using hx
  · rintro ⟨y, hy, rfl⟩
    rw [EuclideanSpace.sphere_zero_eq 1 (by exact zero_le_one), Set.mem_setOf] at hy
    simpa [l2Sphere] using hy
end BN
