-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.isRegFamilyInhabit
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T03:10:50.91592+00:00
-- url     : https://prove2.me/submissions/97e52717-9cdc-49ad-a7ca-a81b640e3917

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_17.hex_85.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjLineChartTarget
import Definitions.hex_38.hex_06.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineLogLogRegularized
import Theorems.hex_b8.hex_63.Thm_ReciprocityTheory_AnForm_P_isRegFamily_inhabited
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
theorem solution : IsRegFamilyInhabitStatement := by
  first
  | exact ReciprocityTheory.AnForm.P.isRegFamily_inhabited
  | (intros; exact ReciprocityTheory.AnForm.P.isRegFamily_inhabited)
  | (apply ReciprocityTheory.AnForm.P.isRegFamily_inhabited <;> first | assumption | infer_instance)
