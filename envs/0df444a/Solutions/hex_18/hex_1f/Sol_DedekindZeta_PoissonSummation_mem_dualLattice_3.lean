-- Prove2me | solution 3 for DedekindZeta.PoissonSummation.mem_dualLattice
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:53:50.788302+00:00
-- url     : https://prove2.me/submissions/592c1a78-7a12-4b31-95d4-1ab9d305c4c3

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
