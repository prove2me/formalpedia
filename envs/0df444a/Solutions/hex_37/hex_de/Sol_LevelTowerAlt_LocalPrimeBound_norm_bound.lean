-- Prove2me | solution 1 for LevelTowerAlt.LocalPrimeBound.norm_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:22:27.476194+00:00
-- url     : https://prove2.me/submissions/1ad3826e-7012-4fd5-a8f5-cc21609b3e81

import Mathlib
import Definitions.hex_20.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PDifferentExtNorm
import Definitions.hex_3a.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PRootsOfUnityValuation
import Definitions.hex_42.hex_40.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_NormBound
import Theorems.hex_2e.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_DifferentExtNorm_full_d99c14a719e7


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open LevelTowerAlt LevelTowerAlt.LocalPrimeBound
variable {L : Type} [Field L] [NumberField L]
namespace LevelTowerAlt.LocalPrimeBound
theorem _root_.solution {E : Type} [Field E] [NumberField E] (ι : E →+* L) (S : Finset ℕ) (k : ℕ → 𝓞 L)
    (hk : ∀ p ∈ S, k p ≠ 0 ∧
      Real.log (Ideal.absNorm (Ideal.span {k p})) ≤ Module.finrank ℚ L * (2 * (Real.log p / ((p : ℝ) - 1)))) :
    (differentIdeal ℤ (𝓞 E)).map (RingOfIntegers.mapRingHom ι) * Ideal.span {∏ p ∈ S, k p} ≠ ⊥ ∧
    Real.log (Ideal.absNorm ((differentIdeal ℤ (𝓞 E)).map (RingOfIntegers.mapRingHom ι) *
        Ideal.span {∏ p ∈ S, k p})) / Module.finrank ℚ L ≤
      2 * (∑ p ∈ S, Real.log (p : ℝ) / ((p : ℝ) - 1)) +
        2 * Real.log (|(discr E : ℝ)| ^ (1 / (Module.finrank ℚ E : ℝ))) := by
  obtain ⟨hne, hlog⟩ := GroundTheory.Heights₂.Heights.NineStatements.DifferentExtNorm.full E L ι
  change (differentIdeal ℤ (𝓞 E)).map (RingOfIntegers.mapRingHom ι) ≠ ⊥ at hne
  change Real.log (Ideal.absNorm ((differentIdeal ℤ (𝓞 E)).map (RingOfIntegers.mapRingHom ι))) = _ at hlog
  set I := (differentIdeal ℤ (𝓞 E)).map (RingOfIntegers.mapRingHom ι) with hI
  have hspan : Ideal.span {∏ p ∈ S, k p} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact Finset.prod_ne_zero_iff.2 fun p hp => (hk p hp).1
  refine ⟨by rw [Ne, Ideal.mul_eq_bot, not_or]; exact ⟨hne, hspan⟩, ?_⟩
  have hn : (0 : ℝ) < Module.finrank ℚ L := Nat.cast_pos.2 Module.finrank_pos
  have hN : ∀ p ∈ S, (Ideal.absNorm (Ideal.span {k p}) : ℝ) ≠ 0 := fun p hp => by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact (hk p hp).1
  have hNI : (Ideal.absNorm I : ℝ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    exact hne
  rw [map_mul, ← Ideal.prod_span_singleton, map_prod, Nat.cast_mul, Nat.cast_prod,
    Real.log_mul hNI (Finset.prod_ne_zero_iff.2 hN), Real.log_prod hN, hlog]
  have hB : ∑ p ∈ S, Real.log (Ideal.absNorm (Ideal.span {k p})) ≤
      Module.finrank ℚ L * (2 * ∑ p ∈ S, Real.log (p : ℝ) / ((p : ℝ) - 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun p hp => (hk p hp).2
  have hdE : (discr E : ℝ) ≠ 0 := by exact_mod_cast NumberField.discr_ne_zero E
  have hR : 0 ≤ GroundTheory.Heights₂.Heights.NineStatements.logRd E := by
    unfold GroundTheory.Heights₂.Heights.NineStatements.logRd
    refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
    have h1 : (1 : ℤ) ≤ |discr E| := Int.one_le_abs (NumberField.discr_ne_zero E)
    exact_mod_cast h1
  have hlogd : Real.log (|(discr E : ℝ)| ^ (1 / (Module.finrank ℚ E : ℝ))) =
      GroundTheory.Heights₂.Heights.NineStatements.logRd E := by
    unfold GroundTheory.Heights₂.Heights.NineStatements.logRd
    rw [Real.log_rpow (abs_pos.2 hdE)]
    ring
  rw [hlogd, add_div, mul_div_cancel_left₀ _ hn.ne']
  have hB' : (∑ p ∈ S, Real.log (Ideal.absNorm (Ideal.span {k p}))) / Module.finrank ℚ L ≤
      2 * ∑ p ∈ S, Real.log (p : ℝ) / ((p : ℝ) - 1) := by
    rw [div_le_iff₀ hn]
    linarith [hB]
  linarith
end LevelTowerAlt.LocalPrimeBound
