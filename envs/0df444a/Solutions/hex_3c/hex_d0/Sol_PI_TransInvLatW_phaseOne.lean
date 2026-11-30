-- Prove2me | solution 1 for PI.TransInvLatW.phaseOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:37:44.770905+00:00
-- url     : https://prove2.me/submissions/6e023b81-9ca2-442d-bd92-d30380a31814

import Definitions.hex_70.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TranslationInvariantLattice_TransInvLatOfPhase
import Definitions.hex_3f.hex_4b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AreaLat
import Definitions.hex_dd.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TranslationInvariantLattice_TransInvLatMain
import Theorems.hex_f0.hex_31.Thm_area_lattice_formula


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical Complex
open PI PI.TransInvLatW
namespace PI.TransInvLatW
theorem _root_.solution : PhaseOne := by
  intro w₁ w₂ hD x ω m _hm hx hω
  obtain ⟨hA, hint⟩ := area_lattice_formula w₁ w₂ hD
  obtain ⟨n, hn⟩ := hint _ hx ω hω
  set D := ((starRingEnd ℂ) w₁ * w₂).im with hDdef
  set a := (m : ℂ) * (x / 2) with ha
  have hca : (m : ℂ) * ((starRingEnd ℂ) x / 2) = (starRingEnd ℂ) a := by
    rw [ha, map_mul, map_div₀, Complex.conj_natCast, Complex.conj_ofNat]
  have hkey : x * (starRingEnd ℂ) (2 * (m : ℂ) * ω) - 2 * (m : ℂ) * ω * (starRingEnd ℂ) x =
      4 * (a * (starRingEnd ℂ) ω - ω * (starRingEnd ℂ) a) := by
    rw [map_mul, map_mul, Complex.conj_natCast, Complex.conj_ofNat]
    linear_combination (-4 * (starRingEnd ℂ) ω) * ha - (4 * ω) * hca
  have him : a * (starRingEnd ℂ) ω - ω * (starRingEnd ℂ) a =
      -2 * (((starRingEnd ℂ) a * ω).im : ℂ) * I := by
    apply Complex.ext <;> simp <;> ring
  rw [hkey, him, hn, hA]
  have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hD
  rcases abs_cases D with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
    have : (Real.pi : ℂ) * (4 * (-2 * (((n : ℝ) * D : ℝ) : ℂ) * I)) / (2 * (D : ℂ)) =
        ((-2 * n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) := by
      push_cast; field_simp; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  · rw [h]
    have hD'' : ((-D : ℝ) : ℂ) ≠ 0 := by push_cast; exact neg_ne_zero.mpr hD'
    have : (Real.pi : ℂ) * (4 * (-2 * (((n : ℝ) * D : ℝ) : ℂ) * I)) / (2 * ((-D : ℝ) : ℂ)) =
        ((2 * n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) := by
      push_cast at hD'' ⊢; field_simp; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
end PI.TransInvLatW
