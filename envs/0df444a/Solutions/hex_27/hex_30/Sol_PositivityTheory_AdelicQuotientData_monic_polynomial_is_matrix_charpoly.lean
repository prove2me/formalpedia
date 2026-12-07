-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.monic_polynomial_is_matrix_charpoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:56:04.954171+00:00
-- url     : https://prove2.me/submissions/c444f95c-f179-49c1-8b61-b400de37ab8b

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_c2.hex_80.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_UnipotentBlockMeasure
import Theorems.hex_b9.hex_e4.Thm_PositivityTheory_AdelicQuotientData_HermitianFormNormLemmas_props
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
theorem _root_.solution : D0 → ColumnConjugationMeasure → N1 := by
  intro hD0 hM E _ _ _ k d hd
  exact HermitianFormNormLemmas.props (hD0 E k).2.2.2.2.1 (hM E k) d hd
end PositivityTheory.AdelicQuotientData
