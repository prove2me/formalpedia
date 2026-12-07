-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.height_change_of_D0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:54:15.707085+00:00
-- url     : https://prove2.me/submissions/c400934c-b636-4040-9ecd-bd92cb818d27

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_70.hex_a1.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_HeightParamNonneg
import Theorems.hex_db.hex_27.Thm_P2M_PositivityTheory_AdelicQuotientData_height_param_nonneg_height_pos__d750191173fc
import Theorems.hex_67.hex_0c.Thm_PositivityTheory_AdelicQuotientData_height_param_nonneg_invT_mul
import Theorems.hex_75.hex_f2.Thm_PositivityTheory_AdelicQuotientData_height_param_nonneg_invT_invT
import Theorems.hex_ee.hex_c8.Thm_PositivityTheory_AdelicQuotientData_height_param_nonneg_c2
import Theorems.hex_ac.hex_76.Thm_PositivityTheory_AdelicQuotientData_height_param_nonneg_c3
import Theorems.hex_18.hex_67.Thm_PositivityTheory_AdelicQuotientData_height_param_nonneg_c4
import Theorems.hex_ba.hex_c5.Thm_PositivityTheory_AdelicQuotientData_height_param_nonneg_c5
import Theorems.hex_06.hex_87.Thm_PositivityTheory_AdelicQuotientData_height_param_nonneg_c6
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
namespace PositivityTheory.AdelicQuotientData
theorem _root_.solution : D0 → H0 := by
  intro hD E _ _ _ k
  refine ⟨fun g ξ hξ => ?_, fun γ g ξ => height_param_nonneg.c2 hD γ g ξ, fun t g ξ hξ => height_param_nonneg.c3 hD t g hξ,
    fun C hC => height_param_nonneg.c4 hD C hC, fun C hC => height_param_nonneg.c5 C hC, height_param_nonneg.c6 hD,
    fun g h => ⟨height_param_nonneg.invT_mul g h, height_param_nonneg.invT_invT g⟩⟩
  unfold ht
  exact div_pos (height_param_nonneg.height_pos' g hξ) (Real.rpow_pos_of_pos ((hD E k).1 g) _)
end PositivityTheory.AdelicQuotientData
