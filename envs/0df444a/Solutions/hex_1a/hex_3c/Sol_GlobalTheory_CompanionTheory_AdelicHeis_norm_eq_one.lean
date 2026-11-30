-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AdelicHeis.norm_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:04:03.673797+00:00
-- url     : https://prove2.me/submissions/1a09a59c-8de6-4053-bee0-6e24cd7f3a21

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Theorems.hex_35.hex_d9.Thm_GroundTheory_Global_exists_isCompact_forall_exists_sub_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct Topology Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdelicHeis
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.AdelicHeis
theorem _root_.solution (ψ : AddChar (AdeleRing (𝓞 F) F) ℂ) (hψ : Continuous ψ)
    (hF : ∀ a : F, ψ (algebraMap F (AdeleRing (𝓞 F) F) a) = 1) (x : AdeleRing (𝓞 F) F) : ‖ψ x‖ = 1 := by
  obtain ⟨C, hC, hx⟩ := GroundTheory.Global.exists_isCompact_forall_exists_sub_mem F
  have hD : IsCompact (C ×ˢ (GroundTheory.Global.integralFiniteAdeles (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F)) :
      Set (AdeleRing (𝓞 F) F)) := hC.prod (GroundTheory.Global.isCompact_integralFiniteAdeles F)
  obtain ⟨M, hM⟩ := hD.exists_bound_of_continuousOn hψ.continuousOn
  have hb : ∀ y, ‖ψ y‖ ≤ M := fun y => by
    obtain ⟨k, hk⟩ := hx y
    have := hM _ hk
    have e : ψ y = ψ (y - algebraMap F _ k) := by
      conv_lhs => rw [← sub_add_cancel y (algebraMap F _ k), AddChar.map_add_eq_mul, hF, mul_one]
    rwa [e]
  have hle : ∀ y, ‖ψ y‖ ≤ 1 := fun y => by
    by_contra h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M (not_le.mp h)
    have := hb (n • y)
    rw [AddChar.map_nsmul_eq_pow, norm_pow] at this
    linarith
  have h1 : ‖ψ x‖ * ‖ψ (-x)‖ = 1 := by
    rw [← norm_mul, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, norm_one]
  have := hle x
  have := hle (-x)
  have := norm_nonneg (ψ x)
  nlinarith
end GlobalTheory.CompanionTheory.AdelicHeis
