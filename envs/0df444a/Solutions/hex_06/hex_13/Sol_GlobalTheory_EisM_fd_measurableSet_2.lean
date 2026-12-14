-- Prove2me | solution 2 for GlobalTheory.EisM.fd_measurableSet
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:25:04.748371+00:00
-- url     : https://prove2.me/submissions/f09df26d-64a3-4410-b7c3-388ff1576ae2

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_a4.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableOnFdImPowMulExp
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
open GlobalTheory GlobalTheory.EisM
theorem solution : MeasurableSet ModularGroup.fd := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold ModularGroup.fd; first | fun_prop | continuity | measurability | simp_all | aesop)
