-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.determinant_basic_of_G0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:02:02.085834+00:00
-- url     : https://prove2.me/submissions/7da3fcdb-8246-4918-b2de-73fab692d0ab

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_55.hex_0f.Def_GroundTheory_IdeleRoots_TorusPowers_SatakeBoundAdic
import Definitions.hex_14.hex_8e.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_BaseRankDimension
import Theorems.hex_59.hex_ca.Thm_PositivityTheory_AdelicQuotientData_BaseRankDimension_dt_pos
import Theorems.hex_ad.hex_4d.Thm_PositivityTheory_AdelicQuotientData_BaseRankDimension_dt_mul
import Theorems.hex_cb.hex_e8.Thm_PositivityTheory_AdelicQuotientData_BaseRankDimension_dt_cont
import Theorems.hex_36.hex_1d.Thm_PositivityTheory_AdelicQuotientData_BaseRankDimension_dt_rat
import Theorems.hex_14.hex_c4.Thm_PositivityTheory_AdelicQuotientData_BaseRankDimension_dt_uu
import Theorems.hex_13.hex_1b.Thm_PositivityTheory_AdelicQuotientData_BaseRankDimension_dt_invT
import Theorems.hex_14.hex_92.Thm_PositivityTheory_AdelicQuotientData_BaseRankDimension_dt_torus
import Theorems.hex_f7.hex_95.Thm_PositivityTheory_AdelicQuotientData_BaseRankDimension_dt_split
import Theorems.hex_c1.hex_ee.Thm_PositivityTheory_AdelicQuotientData_BaseRankDimension_dt_kappa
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
theorem _root_.solution : jumpWindows.G0 → D0 := by
  intro hG E _ _ _ k
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hG E k
  exact ⟨BaseRankDimension.dt_pos, BaseRankDimension.dt_mul, BaseRankDimension.dt_cont, BaseRankDimension.dt_rat, BaseRankDimension.dt_uu, BaseRankDimension.dt_invT, BaseRankDimension.dt_split h1 h2,
    fun t g => GlobalTheory.CuspRep.CuspidalL2GL.splitCentre_comm t g, fun s t => GlobalTheory.CuspRep.CuspidalL2GL.splitCentre_add s t,
    BaseRankDimension.dt_torus h3 h4 h5, fun κ hκ hint => BaseRankDimension.dt_kappa κ hκ hint⟩
end PositivityTheory.AdelicQuotientData
