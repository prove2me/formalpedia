-- Prove2me | solution 2 for FourierJacobi.Measure.coe_add_eq_coe_add_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:40:30.197483+00:00
-- url     : https://prove2.me/submissions/26b3b74b-5155-43a1-9a04-40e252e1957a

import Definitions.hex_f6.hex_ad.Def_FourierJacobi_Measure_ShellCollision
import Definitions.hex_47.hex_dc.Def_FourierJacobi_Valuations_KernelIndices
import Definitions.hex_7e.hex_33.Def_FourierJacobi_Measure_JointCollision
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel FourierJacobi.Valuations
open FourierJacobi FourierJacobi.Measure
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
attribute [local instance] FourierJacobi.Measure.jointCollision_t2Space
theorem solution (s n : ℤ) (v : WithTop ℤ) :
    (s : WithTop ℤ) + v = ((s + n : ℤ) : WithTop ℤ) ↔ v = (n : WithTop ℤ) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
