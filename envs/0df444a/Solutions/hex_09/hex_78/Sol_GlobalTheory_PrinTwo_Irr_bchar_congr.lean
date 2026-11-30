-- Prove2me | solution 1 for GlobalTheory.PrinTwo.Irr.bchar_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:46:00.385795+00:00
-- url     : https://prove2.me/submissions/d07509cd-4238-4753-b1b5-00dcba2fcce9

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_35.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedPrincipalSeriesNonzeroAtOneStatement
import Definitions.hex_75.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSeriesZeroOfCoordinateZeroStatement
import Definitions.hex_8d.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSeriesCoordinateLocallyConstantStatement
import Definitions.hex_22.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSeriesCoordinateNearInfinityStatement
import Definitions.hex_cf.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedPrincipalSeriesNoInvariantStatement
import Definitions.hex_2d.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationDilationStableRadialElementStatement
import Definitions.hex_34.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RadialElementDifferenceExistsStatement
import Definitions.hex_73.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferenceSpanLeStableSubspaceStatement
import Definitions.hex_09.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateDifferenceMemSpanStatement
import Definitions.hex_ff.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DilationDifferenceMemSpanStatement
import Definitions.hex_0a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSeriesIrreducibleUnram
import Theorems.hex_6d.hex_4d.Thm_GlobalTheory_PrinTwo_Irr_unram_congr
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_PrinTwo_bchar_one
import Theorems.hex_20.hex_34.Thm_GlobalTheory_PrinTwo_coordL_apply
import Theorems.hex_a8.hex_07.Thm_GlobalTheory_PrinTwo_evL_apply
import Theorems.hex_0a.hex_ac.Thm_GlobalTheory_PrinTwo_val_bor
import Theorems.hex_80.hex_73.Thm_GlobalTheory_PrinTwo_val_nL
import Theorems.hex_60.hex_9b.Thm_GlobalTheory_PrinTwo_val_nU
import Theorems.hex_56.hex_f5.Thm_GlobalTheory_PrinTwo_val_tD
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_PrinTwo_val_wE
import Theorems.hex_13.hex_fe.Thm_GlobalTheory_SmGL_isUnram_absPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.PrinTwo.bchar_one
attribute [local simp] GlobalTheory.PrinTwo.coordL_apply
attribute [local simp] GlobalTheory.PrinTwo.evL_apply
attribute [local simp] GlobalTheory.PrinTwo.val_bor
attribute [local simp] GlobalTheory.PrinTwo.val_nL
attribute [local simp] GlobalTheory.PrinTwo.val_nU
attribute [local simp] GlobalTheory.PrinTwo.val_tD
attribute [local simp] GlobalTheory.PrinTwo.val_wE



set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PrinTwo
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.Irr
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.PrinTwo.Irr
theorem _root_.solution {μ₁ μ₂ : kˣ →* ℂˣ} (h₁ : IsUnram μ₁) (h₂ : IsUnram μ₂) {a d a' d' : kˣ}
    (ha : valuation k (a : k) = valuation k (a' : k)) (hd : valuation k (d : k) = valuation k (d' : k)) :
    bchar μ₁ μ₂ a d = bchar μ₁ μ₂ a' d' := by
  simp only [bchar]
  rw [unram_congr h₁ ha, unram_congr h₂ hd, unram_congr (isUnram_absPow k (1 / 2)) ha,
    unram_congr (isUnram_absPow k (-1 / 2)) hd]
end GlobalTheory.PrinTwo.Irr
