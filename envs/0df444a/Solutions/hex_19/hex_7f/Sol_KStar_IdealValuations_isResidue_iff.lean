-- Prove2me | solution 1 for KStar.IdealValuations.isResidue_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:34:27.569124+00:00
-- url     : https://prove2.me/submissions/d71c399f-53c0-4151-a165-34a797826e09

import Definitions.hex_24.hex_15.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_ResidueUnit
import Definitions.hex_cc.hex_1f.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_Residue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField NumberField.IsCMField NumberField.Units IsDedekindDomain
open scoped nonZeroDivisors
namespace KStar.IdealValuations
variable {K : Type*} [Field K] [NumberField K]
private theorem residueHom_algebraMap (P : Ideal (𝓞 K)) [P.IsMaximal] (a : 𝓞 K) :
    residueHom P (algebraMap (𝓞 K) (locAt P) a) = Ideal.Quotient.mk P a := by
  unfold residueHom
  exact IsLocalization.lift_eq _ a
end KStar.IdealValuations
end

set_option autoImplicit false
open NumberField NumberField.IsCMField NumberField.Units IsDedekindDomain
open scoped nonZeroDivisors
open KStar KStar.IdealValuations
variable {K : Type*} [Field K] [NumberField K]
namespace KStar.IdealValuations
theorem _root_.solution (P : Ideal (𝓞 K)) [P.IsMaximal] (x : K) (r : 𝓞 K ⧸ P) :
    IsResidue P x r ↔ ∃ y : locAt P, (y : K) = x ∧ residueHom P y = r := by
  constructor
  · rintro ⟨a, b, hb, h1, h2⟩
    have hb0 : (b : K) ≠ 0 := by
      intro h
      have : b = 0 := by exact_mod_cast h
      exact hb (this ▸ P.zero_mem)
    have hx : x ∈ locAt P := ⟨a, b, hb, by
      have : x = (a : K) * (b : K)⁻¹ := by rw [← h1]; field_simp
      exact this⟩
    refine ⟨⟨x, hx⟩, rfl, ?_⟩
    have e : (⟨x, hx⟩ : locAt P) * algebraMap (𝓞 K) (locAt P) b
        = algebraMap (𝓞 K) (locAt P) a := Subtype.ext h1
    have e2 := congrArg (residueHom P) e
    rw [map_mul, residueHom_algebraMap, residueHom_algebraMap, ← h2] at e2
    have hb' : Ideal.Quotient.mk P b ≠ 0 := fun h => hb (Ideal.Quotient.eq_zero_iff_mem.mp h)
    exact mul_right_cancel₀ hb' e2
  · rintro ⟨y, rfl, rfl⟩
    obtain ⟨⟨a, b⟩, e⟩ := IsLocalization.surj P.primeCompl y
    refine ⟨a, b, b.2, congrArg Subtype.val e, ?_⟩
    have e2 := congrArg (residueHom P) e
    rwa [map_mul, residueHom_algebraMap, residueHom_algebraMap] at e2
end KStar.IdealValuations
