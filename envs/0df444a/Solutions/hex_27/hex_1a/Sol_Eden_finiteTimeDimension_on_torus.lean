-- Prove2me | solution 1 for Eden.finiteTimeDimension_on_torus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:10:52.973401+00:00
-- url     : https://prove2.me/submissions/42221ca4-a2ba-437e-b402-dba82215a0f5

import Definitions.hex_e3.hex_d5.Def_Eden_SingularValueFunction
import Definitions.hex_d2.hex_97.Def_Eden_VolumeGrowth
import Definitions.hex_ec.hex_e9.Def_Eden_FiniteTimeDimension
import Theorems.hex_f6.hex_a8.Thm_Eden_finiteTimeDimension_eq_target_iff
import Theorems.hex_f2.hex_04.Thm_Eden_torus_subset_attractor


set_option autoImplicit true
noncomputable section
open Set
open Eden
namespace Eden
theorem _root_.solution {c t : ℝ} (hc : 4 < c) (ht : 0 < t)
    {p : PhaseSpace} (hp : p ∈ torus) : finiteTimeDimension c t p = 4 + 4 / c :=
  (finiteTimeDimension_eq_target_iff hc ht (torus_subset_attractor hp)).2 hp
end Eden
