-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.norm_neg_eq_uniformizer_of_primitive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:40:19.723105+00:00
-- url     : https://prove2.me/submissions/a05e0bce-d680-4f1c-b916-9063284885c2

import Mathlib
import Definitions.hex_94.hex_bb.Def_GroundTheory_LocalFields_LubinTateTower
import Definitions.hex_18.hex_99.Def_GroundTheory_LocalFields_LubinTatePrimitive
import Theorems.hex_11.hex_67.Thm_GroundTheory_LocalField_FormalGroup_aeval_ltEisenstein_of_primitive
import Theorems.hex_50.hex_8c.Thm_GroundTheory_LocalField_FormalGroup_norm_neg_eq_coeff_zero
import Theorems.hex_d4.hex_b1.Thm_GroundTheory_LocalField_FormalGroup_lubinTateField_eq_adjoin_of_primitive
import Theorems.hex_21.hex_4a.Thm_GroundTheory_LocalField_FormalGroup_coeff_zero_ltEisenstein
import Theorems.hex_42.hex_33.Thm_GroundTheory_LocalField_FormalGroup_ltEisenstein_monic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IntermediateField
open GroundTheory GroundTheory.LocalField
open ValuativeRel Polynomial Topology
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
variable {π : 𝒪[K]} (hπ : Irreducible π) {f g : PowerSeries 𝒪[K]}
variable [IsSepClosed Ω]
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution (hf : IsLubinTateSeries π f) {n : ℕ}
    {l : IdealPoint Ω (lubinTateFormalGroup hπ (isLubinTateSeries_ltPoly π))}
    (hl : l ∈ lubinTateTorsion Ω (isLubinTateSeries_ltPoly π) n)
    (hl' : l ∉ lubinTateTorsion Ω (isLubinTateSeries_ltPoly π) (n - 1)) :
    Algebra.norm K (-(⟨l.val, val_mem_lubinTateField_of_mem hπ hf (isLubinTateSeries_ltPoly π) hl⟩ :
      lubinTateField Ω hπ hf n)) = (π : K) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := by
    cases n with
    | zero => exact absurd hl hl'
    | succ k => exact ⟨k, rfl⟩
  rw [Nat.add_sub_cancel] at hl'
  have hE : lubinTateField Ω hπ hf (k + 1) = K⟮l.val⟯ :=
    (lubinTateField_eq hπ hf (isLubinTateSeries_ltPoly π) _).trans
      (lubinTateField_eq_adjoin_of_primitive hπ _ hl (by rwa [Nat.add_sub_cancel]))
  rw [norm_neg_eq_coeff_zero hE _ (ltEisenstein_monic π k).1 ?_
    (aeval_ltEisenstein_of_primitive hπ hl hl'), coeff_zero_ltEisenstein]
  rw [(finrank_and_ramificationIndex_lubinTateField_succ hπ hf k).1, (ltEisenstein_monic π k).2]
end GroundTheory.LocalField.FormalGroup
