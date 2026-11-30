-- Prove2me | solution 1 for EdenVerified.p23_asymptoticDimension_lt_target_of_not_mem_torus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T16:37:47.792368+00:00
-- url     : https://prove2.me/submissions/e1604591-2f0f-4313-abba-74b2678f8032

import Definitions.hex_dc.hex_d6.Def_Eden
import Definitions.hex_09.hex_8a.Def_Eden_Solution
import Theorems.hex_b9.hex_d7.Thm_Eden_asymptoticDimension_lt_target_of_not_mem_torus


set_option autoImplicit true
noncomputable section
open Set Filter
open scoped Topology
open Eden
open EdenVerified
namespace EdenVerified
theorem _root_.solution :
    ∀ {c : ℝ} (hc : 4 < c)
    {p : PhaseSpace} (hp : p ∈ attractor) (hT : p ∉ torus),
    asymptoticDimension c p < targetDimension c :=
  @Eden.asymptoticDimension_lt_target_of_not_mem_torus
end EdenVerified
