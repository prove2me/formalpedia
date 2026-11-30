-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.exists_mul_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:22:51.694636+00:00
-- url     : https://prove2.me/submissions/589e20b5-0125-4619-a38f-99ff8f5e4ce3

import Definitions.hex_07.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlaceEqOneOfNotMem
import Definitions.hex_28.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GluedLatticeLocalization
import Theorems.hex_f1.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_place_int_le_one
import Theorems.hex_17.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_place_le_one_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix IsDedekindDomain
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
variable {L : Type} [Field L] [NumberField L] {n : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
theorem _root_.solution {v w : FinitePlace L} (hvw : w ≠ v) (a : L) :
    ∃ t : 𝓞 L, t ∉ v.maximalIdeal.asIdeal ∧ w ((t : L) * a) ≤ 1 := by
  have hne : w.maximalIdeal.asIdeal ≠ v.maximalIdeal.asIdeal := fun h =>
    hvw (FinitePlace.maximalIdeal_injective (HeightOneSpectrum.ext h))
  have hnle : ¬ w.maximalIdeal.asIdeal ≤ v.maximalIdeal.asIdeal := fun h =>
    hne (w.maximalIdeal.isMaximal.eq_of_le v.maximalIdeal.isPrime.ne_top h)
  obtain ⟨p, hpw, hpv⟩ := SetLike.not_le_iff_exists.1 hnle
  have hp0 : (p : L) ≠ 0 := by
    intro h
    have : p = 0 := by exact_mod_cast h
    exact hpv (this ▸ Ideal.zero_mem _)
  have hlt : w (p : L) < 1 := by
    have h1 : w (p : L) ≤ 1 := place_int_le_one w p
    refine lt_of_le_of_ne h1 fun h => ?_
    have h2 := (place_le_one_iff w ((p : L)⁻¹)).1 (by rw [map_inv₀, h, inv_one])
    have h3 : w.maximalIdeal.valuation L (p : L) < 1 :=
      (HeightOneSpectrum.valuation_lt_one_iff_mem _ _).2 hpw
    have h4 : 0 < w.maximalIdeal.valuation L (p : L) :=
      zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hp0)
    rw [map_inv₀, inv_le_one₀ h4] at h2
    exact absurd h3 (not_lt.2 h2)
  by_cases ha : w a = 0
  · exact ⟨1, fun h => v.maximalIdeal.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h), by
      simp [ha]⟩
  · have hapos : 0 < w a := lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm ha)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hapos) hlt
    refine ⟨p ^ k, fun h => hpv (v.maximalIdeal.isPrime.mem_of_pow_mem _ h), ?_⟩
    push_cast
    rw [map_mul, map_pow]
    calc w (p : L) ^ k * w a ≤ (w a)⁻¹ * w a := by gcongr
      _ = 1 := inv_mul_cancel₀ ha
end GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
