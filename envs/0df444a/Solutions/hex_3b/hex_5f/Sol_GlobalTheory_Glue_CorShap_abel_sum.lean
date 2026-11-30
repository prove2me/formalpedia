-- Prove2me | solution 1 for GlobalTheory.Glue.CorShap.abel_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:56:01.85814+00:00
-- url     : https://prove2.me/submissions/f38878c6-ce8f-4b4c-ab3b-62955d5331a9

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_c8.hex_23.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsOfEmbedding
import Definitions.hex_56.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexStabilizer
import Definitions.hex_8e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueNormalizedCyclotomicTrace
import Definitions.hex_24.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubOneMulSumEq
import Definitions.hex_d8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowPrimeStep
import Definitions.hex_64.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CorestrictionCyclotomicShapiroNormalisedTrace
import Theorems.hex_d1.hex_6c.Thm_GlobalTheory_Glue_CorShap_cg_refl
import Theorems.hex_4d.hex_33.Thm_GlobalTheory_Glue_CorShap_cg_trans
import Theorems.hex_5c.hex_eb.Thm_GlobalTheory_Glue_CorShap_cg_add
import Theorems.hex_dd.hex_2c.Thm_GlobalTheory_Glue_CorShap_cg_mul
import Theorems.hex_79.hex_2b.Thm_GlobalTheory_Glue_CorShap_cg_sum
import Theorems.hex_c8.hex_ae.Thm_GlobalTheory_Glue_CorShap_cg_nat
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CycInertial.coe_gen
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.Glue GlobalTheory.Glue.CorShap
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {A : ValuationSubring Ω} {l n : ℕ}
namespace GlobalTheory.Glue.CorShap
theorem _root_.solution [NeZero (l ^ n)] (N j : ℕ) (hj : j ≤ N) (a : Ω) (ha : a ∈ A) (f : ℕ → Ω) (hf : ∀ k, f k ∈ A) (hN : f N = f 0)
    (ta tb : ZMod (l ^ n)) :
    CgA A l n (∑ k ∈ Finset.range N, (a + (f (k + 1) - f k)) * (((if k < j then ta + tb else ta).val : ℕ) : Ω))
      ((f j - f 0) * (tb.val : Ω) + a * ((((N : ZMod (l ^ n)) * ta + j * tb).val : ℕ) : Ω)) := by
  have h1 : CgA A l n (∑ k ∈ Finset.range N, (a + (f (k + 1) - f k)) * (((if k < j then ta + tb else ta).val : ℕ) : Ω))
      (∑ k ∈ Finset.range N, (a + (f (k + 1) - f k)) * ((ta.val : Ω) + if k < j then (tb.val : Ω) else 0)) := by
    refine cg_sum _ _ _ fun k _ => cg_mul _ (add_mem ha (sub_mem (hf _) (hf _))) ?_
    split_ifs with h
    · rw [← Nat.cast_add]; exact cg_nat (by simp)
    · rw [add_zero]; exact cg_refl _
  have h2 : ∑ k ∈ Finset.range N, (a + (f (k + 1) - f k)) * ((ta.val : Ω) + if k < j then (tb.val : Ω) else 0) =
      (f j - f 0) * (tb.val : Ω) + a * ((N * ta.val + j * tb.val : ℕ) : Ω) := by
    have hfil : (Finset.range N).filter (fun k => k < j) = Finset.range j := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib]
    rw [← Finset.sum_filter, hfil, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_range_sub, Finset.sum_range_sub, hN]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; ring
  rw [h2] at h1
  exact cg_trans h1 (cg_add (cg_refl _) (cg_mul _ ha (cg_nat (by simp))))
end GlobalTheory.Glue.CorShap
