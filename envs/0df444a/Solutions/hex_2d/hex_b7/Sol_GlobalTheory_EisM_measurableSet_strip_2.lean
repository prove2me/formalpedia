-- Prove2me | solution 2 for GlobalTheory.EisM.measurableSet_strip
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:24:33.043914+00:00
-- url     : https://prove2.me/submissions/95868660-bee7-4626-841d-513e11c2190b

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_3c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitStripIntegralEqIterated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
noncomputable section
open GlobalTheory GlobalTheory.EisM
theorem solution : MeasurableSet strip := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold strip; first | fun_prop | continuity | measurability | simp_all | aesop)
