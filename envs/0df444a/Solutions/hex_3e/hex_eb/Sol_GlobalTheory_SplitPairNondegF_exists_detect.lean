-- Prove2me | solution 1 for GlobalTheory.SplitPairNondegF.exists_detect
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:20:54.539921+00:00
-- url     : https://prove2.me/submissions/3a26965b-257c-4f95-a153-0684faa6f414

import Mathlib
import Definitions.hex_5f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNsmulFix
import Definitions.hex_20.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntAFSmulMemLatOF
import Definitions.hex_de.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfTraceMul
import Definitions.hex_59.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigmaSigmaOfCm
import Theorems.hex_2c.hex_68.Thm_GlobalTheory_SplitPairNondegF_pairMat_apply
import Theorems.hex_26.hex_92.Thm_GlobalTheory_SplitPairNondegF_hOF_single
import Theorems.hex_10.hex_d2.Thm_GlobalTheory_SplitPairNondegF_pairMat_ne_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_3b.hex_69.Thm_GlobalTheory_FinLatF_symplOHF_add_self
import Theorems.hex_6e.hex_2d.Thm_GlobalTheory_FinLatF_symplOHF_skew
import Theorems.hex_e4.hex_bf.Thm_GlobalTheory_HeisLineF_cAF_cAF
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_45.hex_6d.Thm_GlobalTheory_LeviIso_IsFrame_sum_mul
import Theorems.hex_b0.hex_a0.Thm_GlobalTheory_SplitInvFormF_cAF_cAF
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.SplitPairNondegF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E}
namespace GlobalTheory.SplitPairNondegF
theorem _root_.solution (hσ : ∀ x, σ (σ x) = x) {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) (hS : IsHermND σ JS)
    (hT : IsHermND σ JT) {ξ₀ : E} (hξ0 : ξ₀ ≠ 0) (hξ : σ ξ₀ = -ξ₀) {e : AEF F E} (he : IsSplitIdemF σ e)
    {y : WOF F E nS nT} (hyY : ∀ i j, cAF σ e * y i j = y i j) (hy : y ≠ 0) :
    ∃ g : WOF F E nS nT, (∀ i j, e * g i j = g i j) ∧
      ψ (symplOHF σ JS JT ξ₀ g y - symplOHF σ JS JT ξ₀ y g) ≠ 1 := by
  have hM := pairMat_ne_zero hσ hS hT hy
  obtain ⟨a₀, d₀, had⟩ : ∃ a d, pairMat σ JS JT y a d ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hM (Matrix.ext hc)
  have hcc : cAF σ (cAF σ e) = e := GlobalTheory.HeisLineF.cAF_cAF σ hσ e
  have hMe : pairMat σ JS JT y a₀ d₀ * e = pairMat σ JS JT y a₀ d₀ := by
    rw [pairMat_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    have e1 : cAF σ (y c b) = e * cAF σ (y c b) := by
      conv_lhs => rw [← hyY c b]
      rw [map_mul, hcc]
    linear_combination (-(incAF F E (JS⁻¹ a₀ b) * incAF F E (JT c d₀))) * e1
  have hunit : incAF F E ξ₀⁻¹ * incAF F E ξ₀ = 1 := by rw [← map_mul, inv_mul_cancel₀ hξ0, map_one]
  have hm0 : incAF F E ξ₀ * pairMat σ JS JT y a₀ d₀ ≠ 0 := by
    intro h0
    apply had
    calc pairMat σ JS JT y a₀ d₀ = incAF F E ξ₀⁻¹ * (incAF F E ξ₀ * pairMat σ JS JT y a₀ d₀) := by
          rw [← mul_assoc, hunit, one_mul]
      _ = 0 := by rw [h0, mul_zero]
  obtain ⟨z, hz⟩ := GlobalTheory.AdelicTraceNondeg.trace_pairing_nondeg F E ψ hψ _ hm0
  refine ⟨Matrix.single d₀ a₀ (e * z), fun i j => ?_, ?_⟩
  · by_cases hij : d₀ = i ∧ a₀ = j
    · obtain ⟨rfl, rfl⟩ := hij
      rw [Matrix.single_apply_same, ← mul_assoc, he.1]
    · rw [Matrix.single_apply_of_ne _ _ _ _ _ hij, mul_zero]
  · rw [GlobalTheory.FinLatF.symplOHF_skew σ JS JT hσ hS hT ξ₀ hξ y, sub_neg_eq_add, GlobalTheory.FinLatF.symplOHF_add_self, symplOF,
      hOF_single, ← mul_assoc (pairMat σ JS JT y a₀ d₀) e z, hMe, ← mul_assoc]
    exact hz
end GlobalTheory.SplitPairNondegF
