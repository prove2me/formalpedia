-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.PrimesInProgressions.Dens.zero_count_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:51:03.509477+00:00
-- url     : https://prove2.me/submissions/bb036691-910a-4f9b-8147-42bf0e8f1ce4

import Definitions.hex_2d.hex_26.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_PNTDensBlock
import Definitions.hex_94.hex_a2.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_OneSubTwoCpowLower
import Definitions.hex_df.hex_ef.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_OneLeLogOfThreeLe
import Definitions.hex_78.hex_38.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_ZeroCountFirst
import Theorems.hex_ba.hex_c6.Thm_Formalism_HermitianLattices_Ext_PrimesInProgressions_Dens_count_block0
import Theorems.hex_dd.hex_9b.Thm_Formalism_HermitianLattices_Ext_PrimesInProgressions_Dens_dyadic_index_le_log
import Theorems.hex_fc.hex_d2.Thm_Formalism_HermitianLattices_Ext_PrimesInProgressions_Dens_dyadic_size_le_pow_twelve
import Theorems.hex_05.hex_92.Thm_Formalism_HermitianLattices_Ext_PrimesInProgressions_Dens_log_pow_seven_le_sqrt
import Theorems.hex_0e.hex_a4.Thm_Formalism_HermitianLattices_Ext_PrimesInProgressions_Dens_zero_detection_first
import Theorems.hex_7d.hex_f0.Thm_P2M_Formalism_HermitianLattices_Ext_PrimesInProgressions_Dens_one_le_log_of_three_le__619f5b1cd3f0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Finset
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.PrimesInProgressions Formalism.HermitianLattices.Ext.PrimesInProgressions.Dens
open Formalism.HermitianLattices.Ext.PrimitiveCharacterCasts.ZD Formalism.ZeroFreeDirichlet
namespace Formalism.HermitianLattices.Ext.PrimesInProgressions.Dens
theorem _root_.solution : Count0 := by
  obtain ⟨c, hc0, q₂, hdet⟩ := zero_detection_first
  obtain ⟨q₁, hq₁⟩ := log_pow_seven_le_sqrt (87880000 / c ^ 2)
  refine ⟨100 * (4 * 64 * 26 ^ 3 * 17 * (100 ^ 2 / c ^ 2)), max (max q₁ q₂) 512, ?_⟩
  intro M _ T σ S hM hT hσ hq hS hsp
  have hq512 : 512 ≤ qd M T := le_trans (le_max_right _ _) hq
  have hc := hq₁ (qd M T) (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hq)
  have hq2 : q₂ ≤ qd M T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hq
  have hM' : (3 : ℝ) ≤ M := by exact_mod_cast hM
  have hx6 : 6 ≤ (M : ℝ) * T := by nlinarith
  have hl1 : 1 ≤ Real.log ((M : ℝ) * T) := one_le_log_of_three_le' (by linarith)
  have hX0 : 0 ≤ ((M : ℝ) * T) ^ (24 * (1 - σ)) := by positivity
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp only [card_empty, Nat.cast_zero]; positivity
  have hσ1 : σ ≤ 1 := by
    obtain ⟨-, h1, h2, -⟩ := hS p₀ hp₀
    linarith
  set B : ℝ := 4 * (64 * ((M : ℝ) * T) ^ (24 * (1 - σ))) * (26 * Real.log ((M : ℝ) * T)) ^ 3 *
      (17 * Real.log ((M : ℝ) * T)) *
      ((50 * Real.log ((M : ℝ) * T) * (2 * Real.log ((M : ℝ) * T))) ^ 2 / c ^ 2) with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  classical
  let e : DirichletCharacter ℂ M × ℂ → DirichletCharacter ℂ 1 × ℂ := fun p => (1, p.2)
  have hinj : Set.InjOn e (S : Set (DirichletCharacter ℂ M × ℂ)) := by
    intro p hp p' hp' h
    have h2 : (e p).2 = (e p').2 := congrArg Prod.snd h
    exact Prod.ext ((hS p hp).1.trans (hS p' hp').1.symm) h2
  set S' : Finset (DirichletCharacter ℂ 1 × ℂ) := S.image e with hS'
  have hcard : S'.card = S.card := card_image_of_injOn hinj
  let Sij : ℕ × ℕ → Finset (DirichletCharacter ℂ 1 × ℂ) := fun ij =>
    S'.filter (fun p => c / (((pJd M T : ℝ) + 1) * Real.log (qd M T)) ≤
      ‖blkD (pYd M T) (2 ^ ij.1 * pNd M T) (pYd M T * 2 ^ ij.2) (fun n => p.1 (n : ZMod 1)) p.2‖)
  have hsub : S' ⊆ (range 2 ×ˢ range (pJd M T + 1)).biUnion Sij := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hp
    obtain ⟨h1, h2, h3, h4, h5⟩ := hS a ha
    rw [h1] at h5
    obtain ⟨i, hi, j, hj, hjb⟩ := hdet M T hT hM hq2 a.2 (by linarith) h4 h5
    exact mem_biUnion.2 ⟨(i, j), mem_product.2 ⟨hi, hj⟩, mem_filter.2 ⟨hp, hjb⟩⟩
  have hj : ∀ ij ∈ range 2 ×ˢ range (pJd M T + 1), ((Sij ij).card : ℝ) ≤ B := by
    intro ij hij
    have hjJ : ij.2 < pJd M T + 1 := mem_range.1 (mem_product.1 hij).2
    have hYN : 2 * (qd M T ^ 3 * 2 ^ pJd M T) ≤ qd M T ^ 12 := dyadic_size_le_pow_twelve (qd M T) hq512
    apply count_block0 M T σ c (Sij ij) (2 ^ ij.1 * pNd M T) (pYd M T * 2 ^ ij.2) hM hT hσ hσ1 hq512
      hc0 hc
    · exact Nat.le_mul_of_pos_right _ (by positivity)
    · calc 2 * (pYd M T * 2 ^ ij.2) ≤ 2 * (qd M T ^ 3 * 2 ^ pJd M T) := by
            unfold pYd
            gcongr
            · norm_num
            · omega
        _ ≤ _ := hYN
    · intro p hp
      obtain ⟨a, ha, rfl⟩ := mem_image.1 (mem_filter.1 hp).1
      obtain ⟨-, h2, h3, h4, -⟩ := hS a ha
      exact ⟨h2, h3.le, h4⟩
    · intro p hp p' hp' hne
      obtain ⟨a, ha, rfl⟩ := mem_image.1 (mem_filter.1 hp).1
      obtain ⟨a', ha', rfl⟩ := mem_image.1 (mem_filter.1 hp').1
      exact hsp a ha a' ha' (fun h => hne (by rw [h]))
    · intro p hp
      exact (mem_filter.1 hp).2
  have h1 : (S.card : ℝ) ≤ ∑ ij ∈ range 2 ×ˢ range (pJd M T + 1), ((Sij ij).card : ℝ) := by
    have := (card_le_card hsub).trans card_biUnion_le
    rw [hcard] at this
    exact_mod_cast this
  have h2 : ∑ ij ∈ range 2 ×ˢ range (pJd M T + 1), ((Sij ij).card : ℝ) ≤
      2 * ((pJd M T : ℝ) + 1) * B := by
    have := sum_le_card_nsmul (range 2 ×ˢ range (pJd M T + 1)) (fun ij => ((Sij ij).card : ℝ)) B hj
    simpa using this
  have hJ' : (pJd M T : ℝ) + 1 ≤ 50 * Real.log ((M : ℝ) * T) := by
    have hJ : ((pJd M T : ℕ) : ℝ) + 1 ≤ 25 * Real.log (qd M T) := dyadic_index_le_log (qd M T) (by omega)
    have hqx1 : ((qd M T : ℕ) : ℝ) < (M : ℝ) * T + 1 := Nat.ceil_lt_add_one (by linarith)
    have hq' : (512 : ℝ) ≤ (qd M T : ℝ) := by exact_mod_cast hq512
    have h3 : Real.log (qd M T) ≤ Real.log (2 * ((M : ℝ) * T)) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at h3
    have h4 : Real.log 2 ≤ Real.log ((M : ℝ) * T) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have h3 : 2 * ((pJd M T : ℝ) + 1) * B ≤ 2 * (50 * Real.log ((M : ℝ) * T)) * B := by gcongr
  have h4 : 2 * (50 * Real.log ((M : ℝ) * T)) * B =
      100 * (4 * 64 * 26 ^ 3 * 17 * (100 ^ 2 / c ^ 2)) * ((M : ℝ) * T) ^ (24 * (1 - σ)) *
        Real.log ((M : ℝ) * T) ^ 9 := by
    rw [hB]; ring
  have h5 : Real.log ((M : ℝ) * T) ^ 9 ≤ Real.log ((M : ℝ) * T) ^ 10 :=
    pow_le_pow_right₀ hl1 (by norm_num)
  calc (S.card : ℝ) ≤ 2 * (50 * Real.log ((M : ℝ) * T)) * B := h1.trans (h2.trans h3)
    _ = _ := h4
    _ ≤ _ := by gcongr
end Formalism.HermitianLattices.Ext.PrimesInProgressions.Dens
