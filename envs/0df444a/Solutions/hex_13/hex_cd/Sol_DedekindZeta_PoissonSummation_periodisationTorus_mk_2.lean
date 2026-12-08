-- Prove2me | solution 2 for DedekindZeta.PoissonSummation.periodisationTorus_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:35:07.093405+00:00
-- url     : https://prove2.me/submissions/ec01ea4c-c535-47a6-9828-090bb85ac6db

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
  first | rfl | exact Iff.rfl | (ext; rfl)
