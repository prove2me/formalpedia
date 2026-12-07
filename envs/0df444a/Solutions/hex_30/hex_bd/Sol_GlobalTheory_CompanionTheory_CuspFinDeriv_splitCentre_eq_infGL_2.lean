-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.CuspFinDeriv.splitCentre_eq_infGL
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:35:48.852473+00:00
-- url     : https://prove2.me/submissions/0c677d10-359a-4f02-8d07-e426351957ed

import Mathlib
import Definitions.hex_4f.hex_79.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_CuspInvariantsFinite_CuspInvFin
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_f3.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitCentreDerivativeLieAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspFinDeriv
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
theorem solution (t : ℝ) : GlobalTheory.UnitaryBC.splitCentre E a t = infGL E a (cExp E a t) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
