-- Prove2me | solution 1 for GroundTheory.ProfCoh.mem_range_kummerPicHom_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:26:45.424468+00:00
-- url     : https://prove2.me/submissions/98dc36a5-a133-442c-b6ea-62e94d3ab4f4

import Mathlib
import Definitions.hex_db.hex_c6.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SDivisor
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
import Definitions.hex_19.hex_73.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SInvariantToInvariantsEqZeroIff
import Theorems.hex_c2.hex_d2.Thm_GroundTheory_ProfCoh_h1SUnitsToSPic_injective
import Theorems.hex_c5.hex_cc.Thm_GroundTheory_ProfCoh_exists_h1SUnitsToSPic_eq
import Theorems.hex_80.hex_69.Thm_GroundTheory_ProfCoh_cohomologyMap_nsmul_id_apply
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
theorem _root_.solution (c : sPic S) :
    (∃ y, kummerPicHom (Ω := Ω) S n y = c) ↔ n • c = 0 := by
  have hK := sUnitsKummerSequence_shortExact (Ω := Ω) S n hnS
  have hg : ∀ h : cohomology (galSUnits S (maxUnramifiedOutside F Ω S)) 1,
      (cohomologyMap (sUnitsKummerSequence S (maxUnramifiedOutside F Ω S) n).g 1).hom h = n • h :=
    fun h => cohomologyMap_nsmul_id_apply (galSUnits S (maxUnramifiedOutside F Ω S)) n 1 h
  constructor
  · rintro ⟨y, rfl⟩
    have h1 := cohomologyMap_g_cohomologyMap_f_apply (S := sUnitsKummerSequence S (maxUnramifiedOutside F Ω S) n) 1 y
    have h1' := (hg _).symm.trans h1
    have h2 := congrArg (h1SUnitsToSPic (Ω := Ω) S) h1'
    exact (map_nsmul (h1SUnitsToSPic (Ω := Ω) S) n _).symm.trans (h2.trans (map_zero _))
  · intro hc
    obtain ⟨h, rfl⟩ := exists_h1SUnitsToSPic_eq (Ω := Ω) S (NeZero.ne n) hnS c hc
    have hh : n • h = 0 := h1SUnitsToSPic_injective S (by rw [map_nsmul, hc, map_zero])
    obtain ⟨y, hy⟩ := exists_cohomologyMap_f_eq hK 1 h ((hg h).trans hh)
    exact ⟨y, congrArg (h1SUnitsToSPic (Ω := Ω) S) hy⟩
end GroundTheory.ProfCoh
