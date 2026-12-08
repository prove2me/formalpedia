-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.CuspFinDeriv.splitCentre_eq_infGL
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:15:18.588856+00:00
-- url     : https://prove2.me/submissions/2427e0ca-0611-44f8-8c58-e09f49eca06b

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
  | (try unfold GlobalTheory.UnitaryBC.splitCentre; try unfold infGL; try unfold cExp; first | rfl | ring | abel | norm_num | simp_all | grind)
