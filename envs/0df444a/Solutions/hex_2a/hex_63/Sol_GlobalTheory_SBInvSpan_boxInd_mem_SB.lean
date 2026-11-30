-- Prove2me | solution 1 for GlobalTheory.SBInvSpan.boxInd_mem_SB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:39:00.815771+00:00
-- url     : https://prove2.me/submissions/432a23be-6fde-4a5b-ba35-64a2e429b920

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_9d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCombinationGlLattice
import Theorems.hex_06.hex_18.Thm_GlobalTheory_SplitWeil_Model_secondCountable_and_t2_local_field


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix
open Filter Topology GlobalTheory.SplitWeil GlobalTheory.SplitFlip
noncomputable section
open GlobalTheory GlobalTheory.SBInvSpan
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {m p : Type} [Fintype m] [Fintype p]
namespace GlobalTheory.SBInvSpan
theorem _root_.solution {t : k} (ht : t ≠ 0) (X' : Matrix m p k) : boxInd t X' ∈ SB (Matrix m p k) := by
  obtain ⟨_, _⟩ := GlobalTheory.SplitWeil.Model.secondCountable_and_t2_local_field (k := k)
  have hcont : Continuous fun Z : Matrix m p k => t⁻¹ • (Z - X') := by fun_prop
  have hUo : IsOpen {Z : Matrix m p k | ∀ i j, (t⁻¹ • (Z - X')) i j ∈ 𝒪[k]} :=
    (isOpen_intMatrix (k := k) (m := m) (n := p)).preimage hcont
  have hUc : IsClosed {Z : Matrix m p k | ∀ i j, (t⁻¹ • (Z - X')) i j ∈ 𝒪[k]} :=
    (isCompact_intMatrix (k := k) (m := m) (n := p)).isClosed.preimage hcont
  refine ⟨(IsLocallyConstant.iff_exists_open _).2 fun x => ?_, ?_⟩
  · by_cases hx : ∀ i j, (t⁻¹ • (x - X')) i j ∈ 𝒪[k]
    · refine ⟨_, hUo, hx, fun y hy => ?_⟩
      have hy' : ∀ i j, (t⁻¹ • (y - X')) i j ∈ 𝒪[k] := hy
      simp only [boxInd]; rw [if_pos hy', if_pos hx]
    · refine ⟨_, hUc.isOpen_compl, hx, fun y hy => ?_⟩
      have hy' : ¬ ∀ i j, (t⁻¹ • (y - X')) i j ∈ 𝒪[k] := hy
      simp only [boxInd]; rw [if_neg hy', if_neg hx]
  · refine HasCompactSupport.intro ((isCompact_intMatrix (k := k) (m := m) (n := p)).image
      (f := fun Z => X' + t • Z) (by fun_prop)) fun x hx => ?_
    simp only [boxInd]
    rw [if_neg]
    intro hc
    exact hx ⟨t⁻¹ • (x - X'), hc, by simp [smul_smul, mul_inv_cancel₀ ht]⟩
end GlobalTheory.SBInvSpan
