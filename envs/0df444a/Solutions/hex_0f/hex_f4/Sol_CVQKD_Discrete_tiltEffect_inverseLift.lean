-- Prove2me | solution 1 for CVQKD.Discrete.tiltEffect_inverseLift
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:37:17.863354+00:00
-- url     : https://prove2.me/submissions/37ee9cac-762a-4289-a647-2e55002b5638

import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_14.hex_6f.Def_CVQKD_Discrete_InverseColumns
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_c4.hex_de.Def_CVQKD_Discrete_TiltedEffect
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Theorems.hex_66.hex_2a.Thm_CVQKD_Discrete_tiltEffect_inverseKet

noncomputable section

/-! Exact compression of the full inverse to an arbitrary number cutoff.
The inverse is only specified on the range of the number embedding. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
open CVQKD
open CVQKD.Discrete
open ContinuousLinearMap

theorem solution (m : ℕ) {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) :
    (tiltEffect d w g).comp (inverseLift m d w g) = numberEmbed m := by
  apply levels_ext
  intro j
  rw [comp_apply, inverseLift, modeColumns_unit, tiltEffect_inverseKet hd, numberEmbed_unit]
