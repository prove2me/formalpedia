-- Prove2me | solution 3 for DedekindZeta.PoissonSummation.periodisationTorus_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:35:48.185483+00:00
-- url     : https://prove2.me/submissions/d6019c7f-49b1-40d7-9cc8-54156f20e9a4

import Mathlib
import Definitions.hex_09.hex_26.Def_DedekindZeta_PoissonSummation
set_option autoImplicit true
open MeasureTheory Module
open scoped FourierTransform RealInnerProductSpace
open DedekindZeta DedekindZeta.PoissonSummation
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
  (f : SchwartzMap V ℂ)
theorem solution (x : V) :
    periodisationTorus L f (QuotientAddGroup.mk x) = periodisation L f x := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold periodisationTorus; try unfold QuotientAddGroup.mk; try unfold periodisation; first | rfl | ring | abel | norm_num | simp_all | grind)
