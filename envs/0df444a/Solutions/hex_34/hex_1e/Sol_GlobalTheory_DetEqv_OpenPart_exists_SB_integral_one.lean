-- Prove2me | solution 1 for GlobalTheory.DetEqv.OpenPart.exists_SB_integral_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:38:04.392016+00:00
-- url     : https://prove2.me/submissions/ab833d48-9a41-40b6-bc02-f2b7d032d366

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_ac.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreSBEventuallySliceEq
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapEqZeroOfFiberIntegral
import Definitions.hex_2b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearChangeOfVariablesLocalFieldMatrix
import Definitions.hex_3b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitWeilEquivariantFunctionalUnique
import Theorems.hex_97.hex_10.Thm_GlobalTheory_DetEqv_OpenPart_nonarchimedean_local_field_t2Space
import Theorems.hex_ef.hex_a9.Thm_GlobalTheory_SplitWeil_HasConductor_isLocallyConstant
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
    (p : ℕ) : ∃ χ : SB (Fin p → k), ∫ u, (χ : (Fin p → k) → ℂ) u ∂(Measure.pi fun _ : Fin p => ν) = 1 := by
  haveI := secondCountable k
  haveI := nonarchimedean_local_field_t2Space k
  have hc : IsCompact (𝒪[k] : Set k) := IsNonarchimedeanLocalField.isCompact_closedBall k 1
  have ho : IsOpen (𝒪[k] : Set k) := Valuation.isOpen_integer
  set K : Set (Fin p → k) := Set.pi univ fun _ => (𝒪[k] : Set k) with hKdef
  have hKc : IsCompact K := isCompact_univ_pi fun _ => hc
  have hKo : IsOpen K := isOpen_set_pi finite_univ fun _ _ => ho
  have hcl : IsClopen K := ⟨hKc.isClosed, hKo⟩
  set m : Measure (Fin p → k) := Measure.pi fun _ : Fin p => ν
  have h1 : m K ≠ 0 := (hKo.measure_pos m ⟨0, fun _ _ => zero_mem 𝒪[k]⟩).ne'
  have h2 : m K ≠ ⊤ := hKc.measure_lt_top.ne
  have h3 : (m.real K : ℂ) ≠ 0 := by
    exact_mod_cast (ENNReal.toReal_pos h1 h2).ne'
  refine ⟨⟨K.indicator fun _ => (m.real K : ℂ)⁻¹, mem_SB_of_subset
    (LocallyConstant.indicator (LocallyConstant.const _ (m.real K : ℂ)⁻¹) hcl).isLocallyConstant hKc fun x hx => ?_⟩, ?_⟩
  · by_contra hn
    exact hx (indicator_of_notMem hn _)
  · show ∫ u, K.indicator (fun _ => (m.real K : ℂ)⁻¹) u ∂m = 1
    rw [integral_indicator_const _ hKo.measurableSet, Complex.real_smul, mul_inv_cancel₀ h3]
end GlobalTheory.DetEqv.OpenPart
