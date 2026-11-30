-- Prove2me | solution 1 for Section4.RealForms.EisensteinDomination.half_nat_lt_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:52:23.607319+00:00
-- url     : https://prove2.me/submissions/1bcce56a-55d9-4e3f-8740-b811f5982823

import Definitions.hex_2a.hex_10.Def_Section4_EisensteinPositivity
import Definitions.hex_8a.hex_7c.Def_Section4_FiniteHalfspace
import Mathlib.NumberTheory.ModularForms.Bounds
import Definitions.hex_86.hex_3e.Def_Section4_EisensteinDomination

set_option autoImplicit false
open Filter Metric Set Asymptotics
open scoped MatrixGroups UpperHalfPlane Topology
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.EisensteinDomination
namespace Section4.RealForms.EisensteinDomination
theorem _root_.solution (k : ℕ) (hkpos : 0 < k) (hk4 : k % 4 = 0) :
    k / 2 < k - 1 := by
  have hkge : 4 ≤ k := AdmissibleWeight.four_le hkpos hk4
  omega
end Section4.RealForms.EisensteinDomination
