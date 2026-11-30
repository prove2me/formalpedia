-- Prove2me | solution 1 for Formalism.MainNotions.ElementDenominator.CongruenceModules.thmA_of_claim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:08:56.858152+00:00
-- url     : https://prove2.me/submissions/0cf6aa90-ec18-4348-bf1a-06118ff2565c

import Definitions.hex_ce.hex_e3.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheoremOfExplicit
import Definitions.hex_62.hex_b0.Def_Formalism_PadicSubsetSums_StableGradedCounts_LiftingTheExponent
import Definitions.hex_3a.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalTheoremOfGoodExtensions
import Theorems.hex_d7.hex_92.Thm_Formalism_MainNotions_ElementDenominator_CongruenceModules_Ynum
import Theorems.hex_9f.hex_1b.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_valuationSumBound
import Theorems.hex_5d.hex_ef.Thm_Formalism_MainNotions_ElementDenominator_colLe_mono
import Theorems.hex_c5.hex_b1.Thm_Formalism_MainNotions_ElementDenominator_colLe_of_twoStep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator
namespace Formalism.MainNotions.ElementDenominator.CongruenceModules
theorem _root_.solution {l : ℕ} [hp : Fact l.Prime] (P : LocPrime l) (K LL : FinExt l) (hl : l ≠ 2) (C : ℝ)
    (hC : 160 ≤ C) (H : claimA P K LL) : thmA P K LL C := by
  intro T₁ T₂ F r S η m h up b h1 h2 h3 h4 h5 h6 h7 h8 h9
  obtain ⟨s, h', g, J, hes, hh1, hh2, hJ, h0, hg, hT⟩ :=
    H T₁ T₂ F r S η m h up b ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  refine colLe_mono P K LL F ?_ (colLe_of_twoStep P K LL F _ _ _ _ hT)
  generalize finrank ℚ_[l] ↥(K0 K) = n at hg ⊢
  generalize finrank ↥(K0 K) ↥K.1 = e at hg hes ⊢
  have hY : ((YA l e s h' S η : ℕ) : ℝ) ≤
      80 * ((e : ℝ) * h / l + (e : ℝ) * S + (e : ℝ) * Real.logb l h + 1 + η) :=
    Ynum l e s h h' S η hp.out hl hes hh1 hh2
  have hE : expLift l h J ≤ 18 * h := Formalism.IrreducibleCountingLemmas.WindowSums.valuationSumBound l h J hp.out hl hJ h0
  have hE' : ((expLift l h J : ℕ) : ℝ) ≤ C * ((h : ℝ) + 1) := by
    have : ((expLift l h J : ℕ) : ℝ) ≤ 18 * (h : ℝ) := by exact_mod_cast hE
    have h0' : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    nlinarith
  have hg' : (g : ℝ) ≤ 2 * (((n : ℝ) * e + 1) * r) := by exact_mod_cast hg
  have hY0 : (0 : ℝ) ≤ ((YA l e s h' S η : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold boundA
  set B : ℝ := (e : ℝ) * h / l + (e : ℝ) * S + (e : ℝ) * Real.logb l h + 1 + η with hB
  have hB0 : 0 ≤ B := by linarith
  have hA0 : (0 : ℝ) ≤ ((n : ℝ) * e + 1) * r := by positivity
  have e1 : (g : ℝ) * ((YA l e s h' S η : ℕ) : ℝ) ≤ 2 * (((n : ℝ) * e + 1) * r) * (80 * B) :=
    mul_le_mul hg' hY hY0 (by positivity)
  have e2 : 160 * ((((n : ℝ) * e + 1) * r) * B) ≤ C * ((((n : ℝ) * e + 1) * r) * B) :=
    mul_le_mul_of_nonneg_right hC (mul_nonneg hA0 hB0)
  have e3 : ((n * e * (e + 1) * m : ℕ) : ℝ) * ((expLift l h J : ℕ) : ℝ) ≤
      ((n * e * (e + 1) * m : ℕ) : ℝ) * (C * ((h : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left hE' (Nat.cast_nonneg _)
  push_cast at e3 ⊢
  nlinarith
end Formalism.MainNotions.ElementDenominator.CongruenceModules
