-- Prove2me | solution 1 for RennerKoenig.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T11:19:35.366697+00:00
-- url     : https://prove2.me/submissions/8a0e084d-769e-43ba-b3ae-2bc146c32cf6

import Mathlib
import Definitions.hex_64.hex_73.Def_ScutaruFid_IsDensityOperator
import Definitions.hex_88.hex_86.Def_RennerKoenig_chosenBasis
import Definitions.hex_84.hex_ec.Def_RennerKoenig_traceDist
import Definitions.hex_74.hex_03.Def_RennerKoenig_hsDistSq
import Definitions.hex_01.hex_f5.Def_RennerKoenig_rankOp
import Theorems.hex_9d.hex_8d.Thm_RennerKoenig_lemma_A_2

open RennerKoenig QAlgorithms.Papers.Independent.Dependency50.P13
open scoped InnerProductSpace



theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ σ : H →L[ℂ] H)
    (hρ : ScutaruFid.IsDensityOperator (chosenBasis H) ρ)
    (hσ : ScutaruFid.IsDensityOperator (chosenBasis H) σ)
    (hfin : FiniteDimensional ℂ (LinearMap.range ((ρ - σ : H →L[ℂ] H) : H →ₗ[ℂ] H))) :
    traceDist ρ σ ≤
      (1 / 2 : ℝ) * Real.sqrt ((rankOp (ρ - σ) : ℝ) * hsDistSq ρ σ) := by
  have ha : (ρ-σ).adjoint = ρ-σ := by rw [map_sub,hρ.2.1.1,hσ.2.1.1]
  have bound := RennerKoenig.lemma_A_2 (ρ-σ) (by rw [ha]) hfin
  rw [ha] at bound
  unfold traceDist hsDistSq
  rw [Real.sqrt_mul (Nat.cast_nonneg _),one_div]
  exact mul_le_mul_of_nonneg_left bound (by norm_num)
