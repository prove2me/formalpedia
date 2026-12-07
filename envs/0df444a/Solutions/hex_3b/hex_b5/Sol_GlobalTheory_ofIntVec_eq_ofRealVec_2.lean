-- Prove2me | solution 2 for GlobalTheory.ofIntVec_eq_ofRealVec
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:56:23.245655+00:00
-- url     : https://prove2.me/submissions/97db6843-5fb8-4a33-9e6e-d19bd64f19e0

import Mathlib
import Definitions.hex_d5.hex_66.Def_ReciprocityTheory_ThetaQuasiPeriods_ThetaQuasiPeriodStatement
import Definitions.hex_78.hex_8f.Def_ReciprocityTheory_ThetaQuasiPeriods_Transl
import Definitions.hex_a0.hex_03.Def_ReciprocityTheory_ThetaQuasiPeriods_Change
import Definitions.hex_b6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_MulVecOfRealVecAddMemSpanPeriodLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.PTheta Complex Matrix Filter Topology
open scoped BigOperators Real
open GlobalTheory
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [Fintype ι] [DecidableEq ι]
theorem solution (n : ι → ℤ) : ofIntVec n = ofRealVec fun i => (n i : ℝ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
