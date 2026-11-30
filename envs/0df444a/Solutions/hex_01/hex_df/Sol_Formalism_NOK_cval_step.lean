-- Prove2me | solution 1 for Formalism.NOK.cval_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:48:19.956558+00:00
-- url     : https://prove2.me/submissions/d6a9fffa-37d2-4bb8-89f8-ec4bf72c6804

import Definitions.hex_2e.hex_6e.Def_Formalism_GaussValuationBounds_GaussUnit
import Definitions.hex_08.hex_bb.Def_Formalism_GaussValuationBounds_GaussValueContraction_LemmaCVal
import Theorems.hex_39.hex_93.Thm_Formalism_NOK_cval_gaussV_pow
import Theorems.hex_5a.hex_8d.Thm_Formalism_NOK_cval_gaussV_prod
import Theorems.hex_15.hex_0d.Thm_Formalism_NOK_cval_gaussV_letter
import Theorems.hex_7e.hex_32.Thm_Formalism_NOK_cval_gaussV_C_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.NOK
open scoped ENNReal
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.NOK
theorem _root_.solution (hM : GaussMul) (hA : GaussAdd) (hC : GaussC) (hU : GaussUnit)
    (hE : GaussEis) {ϖ : O} (hϖ : Irreducible ϖ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (E : ℕ → Polynomial O) (u : ℕ → PowerSeries O)
    (hEis : ∀ s, (E s).IsEisensteinAt (Ideal.span {ϖ})) (hdeg : ∀ s, (E s).natDegree = ℓ ^ s)
    (hu : ∀ s, IsUnit (u s)) {ell g a b₀ b₁ s₀ s₁ k : ℕ} (hs : s₀ < s₁)
    (hmem : PowerSeries.C (ϖ ^ a) *
        (∏ s ∈ Finset.range ell, (u s * (E s : PowerSeries O)) ^ g) ^ 2 *
        (u s₀ * (E s₀ : PowerSeries O)) ^ b₀ ∈
      Ideal.span {PowerSeries.C (ϖ ^ k), (u s₁ * (E s₁ : PowerSeries O)) ^ b₁})
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hlt : (a : ℝ) + 2 * g * ell + b₀ / ℓ * τ < b₁ * τ) :
    (k : ℝ) ≤ (a : ℝ) + 2 * g * ell + b₀ / ℓ * τ := by
  have hℓ1 : 1 ≤ ℓ := by omega
  have hℓR : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hℓpos : (0 : ℝ) < ℓ := by linarith
  have hℓne : (ℓ : ℝ) ≠ 0 := hℓpos.ne'
  have hpow1 : (0 : ℝ) < (ℓ : ℝ) ^ s₁ := pow_pos hℓpos _
  have hpow2 : (ℓ : ℝ) ^ s₀ * ℓ ≤ (ℓ : ℝ) ^ s₁ := by
    rw [← pow_succ]; exact pow_le_pow_right₀ (by linarith) (by omega)
  set x : ℝ := τ / (ℓ : ℝ) ^ s₁ with hxdef
  have hx : 0 < x := div_pos hτ0 hpow1
  have hx1 : x * (ℓ : ℝ) ^ s₁ = τ := by rw [hxdef]; field_simp
  have hx0 : x * (ℓ : ℝ) ^ s₀ ≤ τ / ℓ := by
    rw [le_div_iff₀ hℓpos]
    calc x * (ℓ : ℝ) ^ s₀ * ℓ = x * ((ℓ : ℝ) ^ s₀ * ℓ) := by ring
      _ ≤ x * (ℓ : ℝ) ^ s₁ := mul_le_mul_of_nonneg_left hpow2 hx.le
      _ = τ := hx1
  have hVF : ∀ s, gaussV x (u s * (E s : PowerSeries O)) =
      ENNReal.ofReal (min 1 (x * (ℓ : ℝ) ^ s)) := fun s =>
    cval_gaussV_letter hM hU hE hϖ hx hℓ1 (E s) (u s) s (hEis s) (hdeg s) (hu s)
  have hprod : gaussV x ((∏ s ∈ Finset.range ell, (u s * (E s : PowerSeries O)) ^ g) ^ 2)
      ≤ ((2 * g * ell : ℕ) : ℝ≥0∞) := by
    rw [cval_gaussV_pow hM hU hx, cval_gaussV_prod hM hU hx]
    have hterm : ∀ s ∈ Finset.range ell,
        gaussV x ((u s * (E s : PowerSeries O)) ^ g) ≤ (g : ℝ≥0∞) := by
      intro s _
      rw [cval_gaussV_pow hM hU hx, hVF s]
      calc (g : ℝ≥0∞) * ENNReal.ofReal (min 1 (x * (ℓ : ℝ) ^ s)) ≤ (g : ℝ≥0∞) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
        _ = g := mul_one _
    calc ((2 : ℕ) : ℝ≥0∞) * ∑ s ∈ Finset.range ell, gaussV x ((u s * (E s : PowerSeries O)) ^ g)
        ≤ ((2 : ℕ) : ℝ≥0∞) * ∑ s ∈ Finset.range ell, (g : ℝ≥0∞) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ = ((2 * g * ell : ℕ) : ℝ≥0∞) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast <;> ring
  have hR0 : 0 ≤ (a : ℝ) + 2 * g * ell + b₀ / ℓ * τ :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) hτ0.le)
  have hR : (a : ℝ≥0∞) + ((2 * g * ell : ℕ) : ℝ≥0∞) + (b₀ : ℝ≥0∞) * ENNReal.ofReal (τ / ℓ)
      = ENNReal.ofReal ((a : ℝ) + 2 * g * ell + b₀ / ℓ * τ) := by
    have e1 : (a : ℝ) + 2 * g * ell + b₀ / ℓ * τ
        = ((a + 2 * g * ell : ℕ) : ℝ) + (b₀ : ℝ) * (τ / ℓ) := by
      push_cast; ring
    rw [e1, ENNReal.ofReal_add (Nat.cast_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hτ0.le hℓpos.le)),
      ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    push_cast <;> ring
  have hup : gaussV x (PowerSeries.C (ϖ ^ a) *
        (∏ s ∈ Finset.range ell, (u s * (E s : PowerSeries O)) ^ g) ^ 2 *
        (u s₀ * (E s₀ : PowerSeries O)) ^ b₀)
      ≤ ENNReal.ofReal ((a : ℝ) + 2 * g * ell + b₀ / ℓ * τ) := by
    rw [← hR, hM O x hx, hM O x hx, cval_gaussV_C_pow hC hϖ hx.le,
      cval_gaussV_pow hM hU hx (u s₀ * (E s₀ : PowerSeries O)) b₀, hVF s₀]
    exact add_le_add (add_le_add le_rfl hprod)
      (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans hx0)) (by positivity))
  have hQ : gaussV x ((u s₁ * (E s₁ : PowerSeries O)) ^ b₁) = ENNReal.ofReal (b₁ * τ) := by
    rw [cval_gaussV_pow hM hU hx, hVF s₁, hx1, min_eq_right hτ1,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  obtain ⟨c, e, hce⟩ := Ideal.mem_span_pair.mp hmem
  have hlow : min (k : ℝ≥0∞) (ENNReal.ofReal (b₁ * τ)) ≤ gaussV x (PowerSeries.C (ϖ ^ a) *
        (∏ s ∈ Finset.range ell, (u s * (E s : PowerSeries O)) ^ g) ^ 2 *
        (u s₀ * (E s₀ : PowerSeries O)) ^ b₀) := by
    rw [← hce]
    refine le_trans ?_ (hA O x _ _)
    rw [hM O x hx c, hM O x hx e, cval_gaussV_C_pow hC hϖ hx.le, hQ]
    exact min_le_min le_add_self le_add_self
  have hRlt : ENNReal.ofReal ((a : ℝ) + 2 * g * ell + b₀ / ℓ * τ) < ENNReal.ofReal (b₁ * τ) :=
    (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hR0 hlt)).mpr hlt
  rcases min_le_iff.mp (hlow.trans hup) with h | h
  · rw [← ENNReal.ofReal_natCast] at h
    exact (ENNReal.ofReal_le_ofReal_iff hR0).mp h
  · exact absurd h (not_le.mpr hRlt)
end Formalism.NOK
