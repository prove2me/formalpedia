-- Prove2me | solution 4 for GlobalTheory.CompanionTheory.GE.Step.Maps.restrictTop_whole
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:48:29.715691+00:00
-- url     : https://prove2.me/submissions/0295f26c-bc18-4b0c-a9ff-fd47d2709f14

import Mathlib
import Definitions.hex_a3.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistSmulHomApp
import Definitions.hex_2e.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealElementMapsClosedSystemDown
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
  GlobalTheory.CompanionTheory.GE.Step
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Step GlobalTheory.CompanionTheory.GE.Step.Maps
variable {X : Scheme.{0}} {P : X.Modules}
theorem solution (r : Γ(X, ⊤)) : restrictTop (X := X) ⊤ r = r := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
