-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.CuspFormFieldDegree.FormsRecord.deepK_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:07:06.049238+00:00
-- url     : https://prove2.me/submissions/cac56cbd-d377-412a-ace2-6c709a2eb5d0

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Definitions.hex_bd.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ThetaWeightHeightConstants
import Definitions.hex_10.hex_c3.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_TotallyPositiveExponents
import Definitions.hex_d3.hex_61.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_CuspFormNormData
import Theorems.hex_3b.hex_b4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CuspFormFieldDegree_FormsRecord_mem_deepK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.CuspFormFieldDegree
open Formalism.BasicNotions NumberField IsDedekindDomain
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightHeightConstants GlobalTheory.IndefiniteRowSideFullHecke.TotallyPositiveExponents
open scoped TensorProduct ComplexOrder
attribute [instance] FormsRecord.acg FormsRecord.modK FormsRecord.fd FormsRecord.coefAcg FormsRecord.coefMod
open GlobalTheory.IndefiniteRowSideFullHecke.CuspFormFieldDegree.FormsRecord
variable {D : D7} (Φ : FormsRecord D) {j : Lift D.R}
namespace GlobalTheory.IndefiniteRowSideFullHecke.CuspFormFieldDegree.FormsRecord
theorem _root_.solution (h : rho j = 0) (G : ThetaWeight D j) (c₁ : ℝ) : Φ.deepK G c₁ = ⊤ := by
  have := Φ.no_cusp j h
  exact eq_top_iff.2 fun f _ => (Φ.mem_deepK G c₁ f).2 fun a => isEmptyElim a
end GlobalTheory.IndefiniteRowSideFullHecke.CuspFormFieldDegree.FormsRecord
