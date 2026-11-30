-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.local_index_formulas_and_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:34:18.672104+00:00
-- url     : https://prove2.me/submissions/35fe1a8f-1a0c-43af-970c-469df0d5fdef

import Definitions.hex_d7.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PartFiveExplicitOfPropositions
import Definitions.hex_c9.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaFiveOneOfTheoremTwo
import Theorems.hex_42.hex_0d.Thm_Formalism_MainNotions_StandardLattice_piN_eq_range
import Theorems.hex_43.hex_d8.Thm_Formalism_MainNotions_StandardLattice_piN_split
import Theorems.hex_55.hex_9d.Thm_Formalism_MainNotions_StandardLattice_piN_pos
import Theorems.hex_e6.hex_2a.Thm_Formalism_MainNotions_StandardLattice_partial_product_bounds
import Theorems.hex_52.hex_29.Thm_Formalism_MainNotions_StandardLattice_local_index_at_place
import Theorems.hex_b0.hex_c8.Thm_Formalism_LogVandermondeBounds_StandardLattice_cardUnitriangular
import Theorems.hex_66.hex_36.Thm_Formalism_LogVandermondeBounds_StandardLattice_eulerProductBounds
import Theorems.hex_e1.hex_8b.Thm_Formalism_MainNotions_StandardLattice_card_GL_subtype_eq_card_matrix
import Theorems.hex_17.hex_10.Thm_Formalism_MainNotions_StandardLattice_det_eq_one_of_unitriangular
import Theorems.hex_34.hex_50.Thm_Formalism_MainNotions_StandardLattice_rowLevCard_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (D : D7) : LocalIndexFormulasAndBounds D := by
  refine ⟨fun i => ?_, fun n g hg => ?_⟩
  · have : Fact (D.host.g i).Prime := ⟨D.host.g_prime i⟩
    have hc : Fintype.card (ZMod (D.host.g i)) = D.host.g i := ZMod.card _
    have hg2 : 2 ≤ D.host.g i := (D.host.g_prime i).two_le
    obtain ⟨h1, h2⟩ := local_index_at_place (ZMod (D.host.g i)) D.R.k D.R.m D.R.two_le_m D.R.m_even
    rw [hc] at h1 h2
    have e1 : idxColLoc (D.host.g i) D.R.k =
        (D.host.g i : ℝ) ^ (D.R.k * (D.R.k + 1) / 2) * piN D.R.k (D.host.g i) := by
      rw [piN_eq_range, ← h1]
      unfold idxColLoc idxLoc
      rw [card_GL_subtype_eq_card_matrix _ det_eq_one_of_unitriangular]
      have := Formalism.LogVandermondeBounds.StandardLattice.cardUnitriangular (ZMod (D.host.g i)) D.R.k
      rw [hc] at this
      have h3 : Nat.card {A : Matrix (Fin D.R.k) (Fin D.R.k) (ZMod (D.host.g i)) // IsUnitri A} =
          D.host.g i ^ (D.R.k * (D.R.k - 1) / 2) := this
      rw [h3, Nat.card_eq_fintype_card]
      push_cast
      rfl
    have e2 : idxRowLoc (D.host.g i) D.R.k D.R.m =
        (D.host.g i : ℝ) ^ ((D.R.r ^ 2 + 3 * D.R.k + 1 + 2 * D.R.rS) / 2) * piN D.R.r (D.host.g i) := by
      have h2' : _ = (D.host.g i : ℝ) ^ ((D.R.r ^ 2 + 3 * D.R.k + 1 + 2 * D.R.rS) / 2) *
          ∏ j ∈ range D.R.r, (1 - ((D.host.g i : ℝ)⁻¹) ^ (j + 1)) := h2
      rw [piN_eq_range, ← h2']
      unfold idxRowLoc idxLoc
      rw [rowLevCard_holds _ _ _ (D.host.g_prime i) D.R.two_le_m D.R.m_even, Nat.card_eq_fintype_card]
      push_cast
      rfl
    have hr : D.R.r = D.R.k + (D.R.m - 1) := by
      have er : D.R.r = D.R.k + D.R.m - 1 := rfl
      have := D.R.two_le_m
      omega
    have hq : piN D.R.r (D.host.g i) / piN D.R.k (D.host.g i) =
        ∏ j ∈ Ioc D.R.k (D.R.k + (D.R.m - 1)), (1 - ((D.host.g i : ℝ)⁻¹) ^ j) := by
      rw [hr, piN_split, mul_div_cancel_left₀ _ (piN_pos _ _ hg2).ne']
      exact Finset.prod_congr rfl fun j _ => by rw [inv_pow]
    have hy0 : (0 : ℝ) ≤ (D.host.g i : ℝ)⁻¹ := by positivity
    have hy : (D.host.g i : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hg2)
    obtain ⟨t1, t2, -⟩ := partial_product_bounds _ hy0 hy D.R.k (D.R.m - 1)
    refine ⟨e1, e2, ?_, by rw [hq]; exact t2⟩
    rw [hq, ← inv_pow]
    have : 0 ≤ 2 * ((D.host.g i : ℝ)⁻¹) ^ (D.R.k + (D.R.m - 1) + 1) := by positivity
    linarith
  · rw [piN_eq_range]
    exact Formalism.LogVandermondeBounds.StandardLattice.eulerProductBounds (g : ℝ) (by exact_mod_cast hg) n
end Formalism.MainNotions.StandardLattice
