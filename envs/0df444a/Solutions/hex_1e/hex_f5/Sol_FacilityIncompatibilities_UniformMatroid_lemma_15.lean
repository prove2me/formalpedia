-- Prove2me | solution 1 for FacilityIncompatibilities.UniformMatroid.lemma_15
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:51:26.584917+00:00
-- url     : https://prove2.me/submissions/e1b50487-b099-453a-bd38-9179bb0084b0

import Mathlib
import Definitions.hex_f9.hex_37.Def_FacilityIncompatibilities_UniformMatroid_Compression
import Theorems.hex_c4.hex_16.Thm_FacilityIncompatibilities_UniformMatroid_lemma_14

open FacilityIncompatibilities.UniformMatroid

theorem solution {C F : Type*} [Fintype C] [Fintype F] [DecidableEq F] (I : Instance C F)
    (hI : I.Valid) (hU : I.IsUniform) (S O : Finset F) (σO : C → F) (μ : F → F) (π : C → F)
    (hS : I.IsLocalOpt S) (hσO : I.IsOptAssignment O σO)
    (hμ : I.IsSection21Injection O S μ) (hπ : I.IsTieBrokenWMin S O σO μ π) :
    I.openCost (assignImage π) ≤ I.openCost O := by
  have hcard : (assignImage π).card ≤ O.card := by
    by_cases hlt : O.card < S.card
    · have h14 := lemma_14 I hI S O σO μ π hσO hlt hμ hπ
      exact (Finset.card_le_card h14).trans Finset.card_image_le
    · have hPS : assignImage π ⊆ S := by
        intro i hi
        unfold assignImage at hi
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hi
        exact hπ.1.1.1 j
      exact (Finset.card_le_card hPS).trans (by omega)
  rcases isEmpty_or_nonempty F with hF | ⟨⟨i0⟩⟩
  · have h1 : assignImage π = ∅ := Finset.eq_empty_of_isEmpty _
    have h2 : O = ∅ := Finset.eq_empty_of_isEmpty _
    simp [h1, h2]
  · unfold Instance.openCost
    have hc : ∀ i, I.f i = I.f i0 := fun i => hU i i0
    simp only [hc, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hI.f_nonneg i0)
