-- Prove2me | solution 1 for GlobalTheory.EisM.measMu_zm_val_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:57:14.47719+00:00
-- url     : https://prove2.me/submissions/e4f4dc80-2d22-4632-906f-6010a7f55999

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_bd.hex_b6.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ChapterMu
import Definitions.hex_03.hex_80.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_CuspidalUnitaryTwistsClaim
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_d1.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IterULevelValStable
import Definitions.hex_18.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ZsNormCharLeOne
import Definitions.hex_2e.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormCoeffSeqLinearStructure
import Definitions.hex_48.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DirichletCharFiniteFourierTransformProperties
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinTameWeightSecondEqCharacterSumStatement
import Definitions.hex_7d.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MuModelProductIsModularFormCoeffSeqLocallyAlgebrStatement
import Definitions.hex_ef.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsModularFormCoeffSeqEisensteinProductParityStatement
import Definitions.hex_11.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMuModelMeasureOfEigenfunctional
import Theorems.hex_e2.hex_bf.Thm_GlobalTheory_EisM_measMu_val_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
noncomputable section
open GlobalTheory GlobalTheory.EisM
namespace GlobalTheory.EisM
theorem _root_.solution {l : ℕ} [Fact l.Prime] (ι : PadicAlgCl l ≃+* ℂ) (k : ℕ) (u w : ℤ → ℂ) (α : ℂ) (B : ℕ)
    (c : ℕ → ℂ) (hu : ∀ x, ‖ι.symm (u x)‖ ≤ 1) (hw : ∀ x, ‖ι.symm (w x)‖ ≤ 1) (hα : ‖ι.symm α‖ = 1) (r : ℕ)
    (F F' : ℕ → ℕ → ℂ) (δ : ℝ) (hδ : 0 ≤ δ) (hF : ∀ x y : ℕ, ¬ l ∣ x → ¬ l ∣ y → ‖ι.symm (F x y - F' x y)‖ ≤ δ) :
    ‖ι.symm (val B c l α r (Zm k l u w F) - val B c l α r (Zm k l u w F'))‖ ≤
      (∑ n ∈ Finset.range B, ‖ι.symm (c n)‖) * δ := by
  have hZ : ∀ m, ‖ι.symm (Zm k l u w F m - Zm k l u w F' m)‖ ≤ δ := by
    intro m
    have e : Zm k l u w F m - Zm k l u w F' m =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, ∑ x ∈ p.1.divisorsAntidiagonal, ∑ y ∈ p.2.divisorsAntidiagonal,
          if l ∣ p.1 ∨ l ∣ p.2 then 0 else
            (x.1 : ℂ) ^ (k - 2) * u x.1 * w y.1 * (F x.1 y.2 - F' x.1 y.2) := by
      simp only [Zm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    rw [e, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hδ fun p _ => ?_
    rw [map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hδ fun x hx => ?_
    rw [map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hδ fun y hy => ?_
    split_ifs with h
    · rw [map_zero, norm_zero]; exact hδ
    · push_neg at h
      have hx1 : ¬ l ∣ x.1 := fun hd => h.1 (hd.trans (Dvd.intro _ (Nat.mem_divisorsAntidiagonal.1 hx).1))
      have hy2 : ¬ l ∣ y.2 := fun hd => h.2 (hd.trans (Dvd.intro_left _ (Nat.mem_divisorsAntidiagonal.1 hy).1))
      have h1 : ‖ι.symm ((x.1 : ℂ) ^ (k - 2))‖ ≤ 1 := by
        rw [map_pow, map_natCast, norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)
      have h4 := hF x.1 y.2 hx1 hy2
      rw [map_mul, map_mul, map_mul, norm_mul, norm_mul, norm_mul]
      calc ‖ι.symm ((x.1 : ℂ) ^ (k - 2))‖ * ‖ι.symm (u x.1)‖ * ‖ι.symm (w y.1)‖ * ‖ι.symm (F x.1 y.2 - F' x.1 y.2)‖
          ≤ 1 * 1 * 1 * δ := by gcongr; exacts [hu _, hw _]
        _ = δ := by ring
  have e2 : val B c l α r (Zm k l u w F) - val B c l α r (Zm k l u w F') =
      (α ^ r)⁻¹ * ∑ n ∈ Finset.range B, c n * (Zm k l u w F (l ^ r * n) - Zm k l u w F' (l ^ r * n)) := by
    simp only [measMu_val_eq, ← mul_sub, ← Finset.sum_sub_distrib]
  rw [e2, map_mul, norm_mul, map_inv₀, map_pow, norm_inv, norm_pow, hα, one_pow, inv_one, one_mul, map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [map_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hZ _) (norm_nonneg _)
end GlobalTheory.EisM
