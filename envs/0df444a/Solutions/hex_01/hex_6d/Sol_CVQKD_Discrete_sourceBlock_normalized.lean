-- Prove2me | solution 1 for CVQKD.Discrete.sourceBlock_normalized
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:43:37.264534+00:00
-- url     : https://prove2.me/submissions/75864263-58b7-46ff-bbbe-573a3b2bf079

import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_e8.hex_e0.Def_CVQKD_Discrete_Protocol_Preparation
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Theorems.hex_3b.hex_d2.Thm_CVQKD_Discrete_virtualRow_normalized

noncomputable section

/-! Sampling a tensor power before arbitrary whole-block processing. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}
variable (C : Constellation m) (K : Mixing m)

theorem solution (n : ℕ) : ‖sourceBlock C K n‖ ^ 2 = 1 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [sourceBlock, WithLp.ofLp_toLp, modeProduct_norm]
  rw [← Fintype.prod_sum (fun _ : Fin n => fun k : Fin m => ‖virtualRow C K k‖ ^ 2)]
  simp [virtualRow_normalized]
