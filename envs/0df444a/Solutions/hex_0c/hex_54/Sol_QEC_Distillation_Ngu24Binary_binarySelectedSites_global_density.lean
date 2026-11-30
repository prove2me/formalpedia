-- Prove2me | solution 1 for QEC.Distillation.Ngu24Binary.binarySelectedSites_global_density
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T15:24:00.833385+00:00
-- url     : https://prove2.me/submissions/fff3b918-5207-4e2c-a921-9e065eb1e002

import Definitions.hex_e7.hex_8d.Def_QEC_Coding_FiniteFieldMultiplication_Selector
import Definitions.hex_89.hex_be.Def_QEC_Distillation_MultiplicativeQuditProtocol_Register
import Definitions.hex_34.hex_11.Def_QEC_Distillation_MultiplicativeQuditProtocol_BinaryTriples
import Theorems.hex_87.hex_a2.Thm_QEC_Distillation_Ngu24Binary_binaryPi2_symm_apply
import Theorems.hex_b5.hex_ae.Thm_QEC_Distillation_Ngu24Binary_binaryPi3_symm_apply
import Theorems.hex_67.hex_d5.Thm_QEC_Distillation_Ngu24Binary_binarySelectedSites_card_lower
import Theorems.hex_35.hex_69.Thm_QEC_Distillation_assembleTagged_extractBlock
import Theorems.hex_23.hex_33.Thm_QEC_Distillation_extractBlock_assembleTagged
import Theorems.hex_03.hex_5f.Thm_QEC_Distillation_mem_coordinateSupport
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
attribute [local simp] QEC.Distillation.assembleTagged_extractBlock
attribute [local simp] QEC.Distillation.extractBlock_assembleTagged
attribute [local simp] QEC.Distillation.mem_coordinateSupport
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator


attribute [local simp] QEC.Distillation.Ngu24Binary.binaryPi2_symm_apply
attribute [local simp] QEC.Distillation.Ngu24Binary.binaryPi3_symm_apply

set_option autoImplicit false
noncomputable section
open QEC QEC.Distillation QEC.Distillation.Ngu24Binary
open Coding
open scoped BigOperators
universe u
variable (J : Type u)
variable [Fintype J]
namespace QEC.Distillation.Ngu24Binary
theorem _root_.solution :
    (Fintype.card (J × Fin 512) : ℚ) / 512 ≤ (binarySelectedSites J).card := by
  have h : (Fintype.card J : ℚ) ≤ (binarySelectedSites J).card := by
    exact_mod_cast binarySelectedSites_card_lower J
  simpa using h
end QEC.Distillation.Ngu24Binary
