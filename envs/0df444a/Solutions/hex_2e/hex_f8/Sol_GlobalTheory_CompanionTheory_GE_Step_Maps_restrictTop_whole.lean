-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.Step.Maps.restrictTop_whole
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:37:20.64036+00:00
-- url     : https://prove2.me/submissions/edcde5aa-55b1-444c-a70d-4a436ae3a67a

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
  unfold GroundTheory.Arith.SchemeCoh.restrictTop
  simp
