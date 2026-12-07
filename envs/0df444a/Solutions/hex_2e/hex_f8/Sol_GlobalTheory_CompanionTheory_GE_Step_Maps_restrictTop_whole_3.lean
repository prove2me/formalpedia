-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.GE.Step.Maps.restrictTop_whole
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:27:22.195937+00:00
-- url     : https://prove2.me/submissions/be0c115a-5f05-4961-aff1-87d883cf7b93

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
