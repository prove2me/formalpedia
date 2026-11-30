-- Prove2me | solution 1 for P2M_GlobalTheory_SplitFlip_exists_comb_isPrimFrame__c8dbd02932bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:57:21.091077+00:00
-- url     : https://prove2.me/submissions/069dc67c-cdf3-4456-a3e7-bf80b6f42259

import Mathlib
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatesEqPrimFrameLat
import Theorems.hex_a4.hex_8d.Thm_GlobalTheory_SplitFlip_isPrimFrame_iff
import Theorems.hex_aa.hex_eb.Thm_GlobalTheory_SplitFlip_indicator_isPrimFrame_succ
import Theorems.hex_14.hex_03.Thm_GlobalTheory_SplitFlip_det_consBlock
import Theorems.hex_70.hex_96.Thm_GlobalTheory_SplitFlip_consBlock_mul_mem
import Theorems.hex_e9.hex_33.Thm_GlobalTheory_SplitFlip_mem_matLat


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
open Classical
namespace GlobalTheory.SplitFlip
namespace exists_comb_isPrimFrame
theorem _root_.solution.{u} {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [Fintype D] {ϖ : kˣ} (hϖ : IsUnif ϖ) (Λ : Submodule 𝒪[k] (D → k)) (n : ℕ) :
    ∃ (ι : Type u) (_ : Fintype ι) (m : ι → ℂ) (γ : ι → Matrix (Fin n) (Fin n) k) (j : ι → ℕ),
      (∀ i, (γ i).det = ((ϖ : k)⁻¹) ^ j i) ∧
      (∀ Y : Matrix (Fin n) D k, ∑ i, m i * (if γ i * Y ∈ matLat _ Λ then 1 else 0) =
        if IsPrimFrame Λ Y then 1 else 0) ∧
      ∀ x : ℂ, ∑ i, m i * x ^ j i = ∏ i ∈ Finset.range n, (1 - (resCard k : ℂ) ^ i * x) := by
  induction n with
  | zero =>
    refine ⟨PUnit, inferInstance, 1, 1, 0, by simp, fun Y => ?_, by simp⟩
    simp [isPrimFrame_iff, mem_matLat]
  | succ n ih =>
    obtain ⟨ι, _, m, γ, j, h1, h2, h3⟩ := ih
    have : Fintype 𝓀[k] := Fintype.ofFinite _
    choose l hl using IsLocalRing.residue_surjective (R := 𝒪[k])
    refine ⟨ι ⊕ ι × (Fin n → 𝓀[k]), inferInstance, Sum.elim m fun p => -m p.1,
      Sum.elim (fun i => consBlock 1 0 (γ i))
        fun p => consBlock (ϖ : k)⁻¹ ((ϖ : k)⁻¹ • fun i => (l (p.2 i) : k)) (γ p.1),
      Sum.elim j fun p => j p.1 + 1, ?_, fun Y => ?_, fun x => ?_⟩
    · rintro (i | p) <;> simp [det_consBlock, h1, pow_succ']
    · rw [indicator_isPrimFrame_succ hϖ l hl, ← h2, Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [Sum.elim_inl, Sum.elim_inr, consBlock_mul_mem, smul_vecMul, ← smul_add, one_smul, zero_vecMul,
        add_zero, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : γ i * Y.submatrix Fin.succ id ∈ matLat _ Λ
      · simp only [h, true_and, if_true, mul_one, mul_sub, Finset.mul_sum, neg_mul, Finset.sum_neg_distrib]
        ring
      · simp [h]
    · rw [Finset.prod_range_succ, ← h3, Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        resCard, Nat.card_eq_fintype_card, Finset.sum_mul, ← Finset.sum_add_distrib, nsmul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast; ring
end exists_comb_isPrimFrame
end GlobalTheory.SplitFlip
