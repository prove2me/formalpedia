-- Prove2me | solution 1 for GroundTheory.ProfCoh.kummerSUnitsHom_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:21:30.514851+00:00
-- url     : https://prove2.me/submissions/147af9fc-d3a7-49a9-b500-01f0202d5311

import Mathlib
import Definitions.hex_db.hex_c6.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SDivisor
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
import Definitions.hex_19.hex_73.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SInvariantToInvariantsEqZeroIff
import Theorems.hex_98.hex_00.Thm_GroundTheory_ProfCoh_invariantsFunctor_map_nsmul_apply
import Theorems.hex_94.hex_f6.Thm_GroundTheory_ProfCoh_sUnitsKummerSequence_shortExact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum CategoryTheory
universe u
variable {F Ω : Type u} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
  [IsSepClosed Ω]
variable (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n]
  (hnS : ∀ v ∉ S, ((n : ℕ) : 𝓞 F) ∉ v.asIdeal)
include hnS
namespace GroundTheory.ProfCoh
theorem _root_.solution (a : Additive (S.unit F)) :
    kummerSUnitsHom (Ω := Ω) S n hnS a = 0 ↔ ∃ b, n • b = a := by
  refine (δ_H0Iso_inv_eq_zero_iff (sUnitsKummerSequence_shortExact (Ω := Ω) S n hnS) _).trans ?_
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨b, rfl⟩ := sUnitsToInvariants_surjective S (maxUnramifiedOutside F Ω S) w
    refine ⟨b, sUnitsToInvariants_injective S (maxUnramifiedOutside F Ω S) ?_⟩
    rw [map_nsmul]
    refine Eq.trans ?_ hw
    exact (invariantsFunctor_map_nsmul_apply (Ω := Ω) S n _).symm
  · rintro ⟨b, rfl⟩
    refine ⟨sUnitsToInvariants S (maxUnramifiedOutside F Ω S) b, ?_⟩
    exact (invariantsFunctor_map_nsmul_apply (Ω := Ω) S n _).trans (map_nsmul _ _ _).symm
end GroundTheory.ProfCoh
