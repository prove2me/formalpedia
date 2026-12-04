-- Prove2me | solution 1 for PositivityTheory.JacquetShalikaLocal.minuscule_eigenvalue
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T13:23:04.468858+00:00
-- url     : https://prove2.me/submissions/c8c7b131-fa1a-4940-9688-e5d13c849185

import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_a7.hex_ad.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_MinusculeCentralEigen
import Theorems.hex_2d.hex_f3.Thm_GlobalTheory_CompanionTheory_SatakeBound_heckeEigenvector_whittaker
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical HeckeAlgebra
open scoped ValuativeRel Pointwise
open PositivityTheory PositivityTheory.JacquetShalikaLocal
open MinusculeCentralEigen
theorem _root_.solution : L7 := by
  first
  | exact GlobalTheory.CompanionTheory.SatakeBound.heckeEigenvector_whittaker
  | (intros; exact GlobalTheory.CompanionTheory.SatakeBound.heckeEigenvector_whittaker)
  | (apply GlobalTheory.CompanionTheory.SatakeBound.heckeEigenvector_whittaker <;> first | assumption | infer_instance)
