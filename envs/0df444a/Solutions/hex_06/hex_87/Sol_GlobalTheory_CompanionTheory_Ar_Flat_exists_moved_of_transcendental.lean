-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.exists_moved_of_transcendental
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:29:59.174151+00:00
-- url     : https://prove2.me/submissions/b23685f2-0c17-4eb8-be2e-932321b59c3e

import Mathlib
import Definitions.hex_9b.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ExtensionEmbeddings_ExtEmb
import Definitions.hex_cc.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FixedByAutomorphismsMemField
import Theorems.hex_62.hex_c1.Thm_GlobalTheory_CompanionTheory_Ar_Flat_mk_ratFunc_le_aleph0
import Theorems.hex_e6.hex_54.Thm_P2M_RH_ReciprocityTheory_ChartRestriction_B3_iop_extEmb_8be2a7dde6db4d72


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Cardinal Polynomial IntermediateField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
namespace GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution (F : IntermediateField ℚ ℂ)
    (hF : Cardinal.mk F ≤ Cardinal.aleph0) (c : ℂ) (hc : Transcendental F c) :
    ∃ g : ℂ ≃+* ℂ, (∀ a ∈ F, g a = a) ∧ g c ≠ c := by
  have hc1 : Transcendental F (c + 1) := fun h =>
    hc (by simpa using h.sub (isAlgebraic_one (R := F) (A := ℂ)))
  have i0 : Function.Injective (Polynomial.aeval (R := F) c).toRingHom :=
    transcendental_iff_injective.1 hc
  have i1 : Function.Injective (Polynomial.aeval (R := F) (c + 1)).toRingHom :=
    transcendental_iff_injective.1 hc1
  let f : RatFunc F →+* ℂ := IsFractionRing.lift i0
  let g : RatFunc F →+* ℂ := IsFractionRing.lift i1
  obtain ⟨σ, hσ⟩ := ReciprocityTheory.ChartRestriction.B3.iop_extEmb f g (mk_ratFunc_le_aleph0 F hF)
    (by simp [Cardinal.mk_complex, Cardinal.aleph0_lt_continuum]) rfl
  have hfa : ∀ p : F[X], f (algebraMap F[X] (RatFunc F) p) = Polynomial.aeval c p := fun p =>
    IsFractionRing.lift_algebraMap i0 p
  have hga : ∀ p : F[X], g (algebraMap F[X] (RatFunc F) p) = Polynomial.aeval (c + 1) p := fun p =>
    IsFractionRing.lift_algebraMap i1 p
  refine ⟨σ, fun a ha => ?_, fun h => ?_⟩
  · have := hσ (algebraMap F[X] (RatFunc F) (Polynomial.C ⟨a, ha⟩))
    rw [hfa, hga] at this
    simpa using this
  · have := hσ (algebraMap F[X] (RatFunc F) Polynomial.X)
    rw [hfa, hga] at this
    simp only [Polynomial.aeval_X] at this
    rw [h] at this
    simpa using this
end GlobalTheory.CompanionTheory.Ar.Flat
