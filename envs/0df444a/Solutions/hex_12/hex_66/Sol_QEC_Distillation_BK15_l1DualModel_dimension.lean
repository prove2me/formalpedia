-- Prove2me | solution 1 for QEC.Distillation.BK15.l1DualModel_dimension
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T01:00:16.767233+00:00
-- url     : https://prove2.me/submissions/165efe81-25c2-45aa-b276-e0453c829857

import Definitions.hex_66.hex_c4.Def_QEC_Coding_Core_Definitions
import Definitions.hex_21.hex_6d.Def_QEC_Distillation_FifteenQubitH_Code
import Theorems.hex_2a.hex_bb.Thm_QEC_Distillation_BK15_quadraticIndex_card
import Theorems.hex_91.hex_ec.Thm_QEC_Distillation_BK15_l1DualCoefficientMap_injective
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator



set_option autoImplicit false
open QEC QEC.Distillation QEC.Distillation.BK15
open QEC Coding
namespace QEC.Distillation.BK15
theorem _root_.solution : Dimension L1DualModel = 11 := by
  rw [Dimension_eq_finrank_carrier]
  change Module.finrank Bit (LinearMap.range l1DualCoefficientMap) = 11
  rw [LinearMap.finrank_range_of_inj l1DualCoefficientMap_injective,
    Module.finrank_prod, Module.finrank_pi]
  simp [quadraticIndex_card]
end QEC.Distillation.BK15
