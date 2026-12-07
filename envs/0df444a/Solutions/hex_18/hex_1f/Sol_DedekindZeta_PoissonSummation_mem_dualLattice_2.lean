-- Prove2me | solution 2 for DedekindZeta.PoissonSummation.mem_dualLattice
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:46:28.19478+00:00
-- url     : https://prove2.me/submissions/2c6faf44-b3d4-4228-8584-09d296465d8c

import Mathlib
import Definitions.hex_09.hex_26.Def_DedekindZeta_PoissonSummation
set_option autoImplicit true
open MeasureTheory Module
open scoped FourierTransform RealInnerProductSpace
open DedekindZeta DedekindZeta.PoissonSummation
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
theorem solution {L : Submodule ℤ V} {w : V} :
    w ∈ dualLattice L ↔ ∀ v ∈ L, (⟪w, v⟫ : ℝ) ∈ (1 : Submodule ℤ ℝ) := by 
  exact Iff.rfl
