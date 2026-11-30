-- Prove2me | solution 1 for GlobalTheory.DetEqv.OpenPart.integrable_slice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:38:05.368239+00:00
-- url     : https://prove2.me/submissions/cf07db6c-5f69-4507-b595-1bd7ccb314c1

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_ac.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreSBEventuallySliceEq
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapEqZeroOfFiberIntegral
import Definitions.hex_2b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearChangeOfVariablesLocalFieldMatrix
import Definitions.hex_3b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitWeilEquivariantFunctionalUnique
import Theorems.hex_97.hex_10.Thm_GlobalTheory_DetEqv_OpenPart_nonarchimedean_local_field_t2Space
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_87.hex_0e.Thm_GlobalTheory_SplitWeil_secondCountable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DetEqv GlobalTheory.DetEqv.OpenPart
open Set Filter Topology Matrix MeasureTheory GlobalTheory.SplitWeil ValuativeRel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.DetEqv.OpenPart
theorem _root_.solution [MeasurableSpace k] [BorelSpace k] (ν : Measure k) [ν.IsAddHaarMeasure]
    {Z : Type} [TopologicalSpace Z] {p : ℕ} (F : SB ((Fin p → k) × Z)) (z : Z) :
    Integrable (fun u => (F : (Fin p → k) × Z → ℂ) (u, z)) (Measure.pi fun _ : Fin p => ν) := by
  haveI := secondCountable k
  haveI := nonarchimedean_local_field_t2Space k
  have h : (fun u => (F : (Fin p → k) × Z → ℂ) (u, z)) ∈ SB (Fin p → k) :=
    mem_SB_of_subset (F.2.1.comp_continuous (continuous_id.prodMk continuous_const))
      (F.2.2.isCompact.image continuous_fst) fun u hu => ⟨(u, z), subset_tsupport _ hu, rfl⟩
  exact h.1.continuous.integrable_of_hasCompactSupport h.2
end GlobalTheory.DetEqv.OpenPart
