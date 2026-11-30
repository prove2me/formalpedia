-- Prove2me | solution 1 for GlobalTheory.SplitFlip.isPrimFrame_succ_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:37:00.956154+00:00
-- url     : https://prove2.me/submissions/bf4dc44c-7e2c-4250-aba5-cce1b90caee9

import Mathlib
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatesEqPrimFrameLat
import Theorems.hex_2c.hex_c2.Thm_GlobalTheory_SplitFlip_IsUnif_inv_notMem
import Theorems.hex_44.hex_58.Thm_GlobalTheory_SplitFlip_IsUnif_inv_mul_inv_mem
import Theorems.hex_68.hex_94.Thm_GlobalTheory_SplitFlip_smul_mem_of_int
import Theorems.hex_a4.hex_8d.Thm_GlobalTheory_SplitFlip_isPrimFrame_iff
import Theorems.hex_60.hex_91.Thm_GlobalTheory_SplitFlip_cons_vecMul_rows

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {D : Type*}
variable {n : ℕ}
namespace GlobalTheory.SplitFlip
theorem _root_.solution [Fintype D] {ϖ : kˣ} (hϖ : IsUnif ϖ) {Λ : Submodule 𝒪[k] (D → k)}
    (Y : Matrix (Fin (n + 1)) D k) :
    IsPrimFrame Λ Y ↔ IsPrimFrame Λ (Y.submatrix Fin.succ id) ∧ Y.row 0 ∈ Λ ∧
      ∀ c : Fin n → k, (∀ i, c i ∈ 𝒪[k]) → (ϖ : k)⁻¹ • (Y.row 0 + c ᵥ* Y.submatrix Fin.succ id) ∉ Λ := by
  rw [isPrimFrame_iff, isPrimFrame_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun i => h1 i.succ, fun c hc i => ?_⟩, h1 0, fun c _ hc => hϖ.inv_notMem ?_⟩
    · exact h2 (Fin.cons 0 c) (by rwa [cons_vecMul_rows, zero_smul, zero_add]) i.succ
    · exact h2 (Fin.cons (ϖ : k)⁻¹ ((ϖ : k)⁻¹ • c)) (by rwa [cons_vecMul_rows, smul_vecMul, ← smul_add]) 0
  · rintro ⟨⟨h1, h2⟩, h0, h3⟩
    refine ⟨Fin.cases h0 h1, fun c hc => ?_⟩
    rw [← Fin.cons_self_tail c, cons_vecMul_rows] at hc
    have hc0 : c 0 ∈ 𝒪[k] := by
      by_contra hc0
      have hne : c 0 ≠ 0 := fun h => hc0 (h ▸ zero_mem _)
      have h4 := smul_mem_of_int (hϖ.inv_mul_inv_mem hc0) hc
      rw [mul_smul, smul_add, inv_smul_smul₀ hne, ← smul_vecMul] at h4
      refine h3 _ (h2 _ ?_) h4
      have h5 := smul_mem_of_int hϖ.mem h4
      rw [smul_inv_smul₀ ϖ.ne_zero] at h5
      exact (add_mem_cancel_left h0).1 h5
    exact Fin.cases hc0 (h2 _ ((add_mem_cancel_left (smul_mem_of_int hc0 h0)).1 hc))
end GlobalTheory.SplitFlip
