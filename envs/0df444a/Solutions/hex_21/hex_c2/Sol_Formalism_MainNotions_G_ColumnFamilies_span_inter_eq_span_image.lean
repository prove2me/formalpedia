-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.span_inter_eq_span_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:16:20.807148+00:00
-- url     : https://prove2.me/submissions/a5e8f1b0-ec93-4b37-bea4-9959582058c5

import Definitions.hex_20.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
import Definitions.hex_51.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SaturatedLowerSetSpanOfLowerSetTypesSpan
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_6a.hex_41.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ExistsIsotypicDecomposition
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d2.hex_56.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A1_LeadAt_sum
import Theorems.hex_e4.hex_cf.Thm_Formalism_MainNotions_G_Joints_HomD_add
import Theorems.hex_54.hex_a4.Thm_Formalism_MainNotions_G_Joints_HomD_sum
import Theorems.hex_99.hex_90.Thm_Formalism_MainNotions_G_Joints_HomD_zero
import Theorems.hex_fa.hex_5b.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_add
import Theorems.hex_ee.hex_84.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_sum
import Theorems.hex_0a.hex_70.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints Formalism.MainNotions.LemmaBAlt
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution {O Kf : Type} [CommRing O] [Field Kf] [Algebra O Kf] (hinj : Function.Injective (algebraMap O Kf))
    {σ X : Type} (bO : X → MvPolynomial σ O) (bK : X → MvPolynomial σ Kf)
    (hmap : ∀ x, MvPolynomial.map (algebraMap O Kf) (bO x) = bK x) (hLI : LinearIndependent Kf bK)
    (Y : Submodule Kf (MvPolynomial σ Kf)) (A : Set X)
    (hY : Submodule.span Kf (Set.range bK) ⊓ Y = Submodule.span Kf (bK '' A)) :
    {f | f ∈ Submodule.span O (Set.range bO) ∧ MvPolynomial.map (algebraMap O Kf) f ∈ Y} =
      (Submodule.span O (bO '' A) : Set _) := by
  classical
  have hmaplc : ∀ c : X →₀ O, MvPolynomial.map (algebraMap O Kf) (Finsupp.linearCombination O bO c) =
      Finsupp.linearCombination Kf bK (c.mapRange (algebraMap O Kf) (map_zero _)) := by
    intro c
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_mapRange_index (by intro i; exact zero_smul _ _), Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, hmap, ← MvPolynomial.smul_eq_C_mul]
  ext G
  constructor
  · rintro ⟨hG, hGY⟩
    obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hG
    change (c.sum fun x a => a • bO x) ∈ Submodule.span O (bO '' A)
    refine Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, ?_, rfl⟩)
    have h1 : MvPolynomial.map (algebraMap O Kf) (Finsupp.linearCombination O bO c) ∈
        Submodule.span Kf (bK '' A) := by
      rw [← hY]
      refine ⟨?_, hGY⟩
      rw [hmaplc]
      exact Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨_, rfl⟩
    obtain ⟨l, hl, hle⟩ := (Finsupp.mem_span_image_iff_linearCombination Kf).1 h1
    rw [hmaplc] at hle
    have hlc := hLI hle
    have hxl : x ∈ l.support := by
      rw [hlc, Finsupp.mem_support_iff, Finsupp.mapRange_apply]
      intro h0
      exact (Finsupp.mem_support_iff.1 hx) (hinj (by rw [h0, map_zero]))
    exact (Finsupp.mem_supported Kf l).1 hl hxl
  · intro hG
    change G ∈ Submodule.span O (bO '' A) at hG
    induction hG using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, hx, rfl⟩ := hy
      refine ⟨Submodule.subset_span ⟨x, rfl⟩, ?_⟩
      rw [hmap]
      have : bK x ∈ Submodule.span Kf (Set.range bK) ⊓ Y := by
        rw [hY]
        exact Submodule.subset_span ⟨x, hx, rfl⟩
      exact this.2
    | zero => exact ⟨Submodule.zero_mem _, by rw [map_zero]; exact Submodule.zero_mem _⟩
    | add x y _ _ hx hy =>
      exact ⟨Submodule.add_mem _ hx.1 hy.1, by rw [map_add]; exact Submodule.add_mem _ hx.2 hy.2⟩
    | smul a x _ hx =>
      exact ⟨Submodule.smul_mem _ _ hx.1, by
        rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, ← MvPolynomial.smul_eq_C_mul]
        exact Submodule.smul_mem _ _ hx.2⟩
end Formalism.MainNotions.G.ColumnFamilies
