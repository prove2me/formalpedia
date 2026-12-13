-- Prove2me | solution 2 for P2M_Projectivization_measurable_mk__201516f83fba
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:26:20.079461+00:00
-- url     : https://prove2.me/submissions/5082c461-1c18-4859-9f39-59e50727c79f

module
public import Definitions.hex_e0.hex_b2.Def_BornVolumeLean_LinearAlgebra_Projectivization_Topology
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Definitions.hex_e7.hex_15.Def_BornVolumeLean_LinearAlgebra_Projectivization_MeasureSpace
set_option autoImplicit false
@[expose] public section
public section
open MeasureTheory Topology
open scoped LinearAlgebra.Projectivization
open Projectivization
variable {K V : Type*}
variable [RCLike K] [NormedAddCommGroup V] [NormedSpace K V] [FiniteDimensional K V]
omit [FiniteDimensional K V]
theorem solution [MeasurableSpace V] [BorelSpace V] :
    Measurable (mk' K : { v : V // v ≠ 0 } → ℙ K V) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
