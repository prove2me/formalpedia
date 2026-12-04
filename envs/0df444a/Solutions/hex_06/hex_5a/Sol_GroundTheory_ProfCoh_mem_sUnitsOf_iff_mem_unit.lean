-- Prove2me | solution 1 for GroundTheory.ProfCoh.mem_sUnitsOf_iff_mem_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:06:30.213475+00:00
-- url     : https://prove2.me/submissions/1bc88973-2ee5-4bd9-bd5b-155e6e0c4b5c

import Mathlib
import Definitions.hex_f1.hex_db.Def_GroundTheory_GlobalFields_SUnits
import Definitions.hex_c5.hex_72.Def_GroundTheory_GlobalFields_KummerTheory_Unramified
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_d1.hex_84.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SUnitsDefs
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_01.hex_56.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SUnits
import Theorems.hex_b0.hex_d2.Thm_GroundTheory_ProfCoh_valuation_le_one_of_isIntegral_integer
import Theorems.hex_29.hex_7e.Thm_GroundTheory_ProfCoh_isIntegral_integer_of_valuation_le_one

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
variable {F : Type u} [Field F] [NumberField F] {L : Type u} [Field L] [NumberField L] [Algebra F L]
variable (S : Set (HeightOneSpectrum (𝓞 F)))
namespace GroundTheory.ProfCoh
theorem _root_.solution {x : Lˣ} :
    x ∈ sUnitsOf S L ↔ x ∈ (placesOver S : Set (HeightOneSpectrum (𝓞 L))).unit L := by
  constructor
  · intro hx w hw
    have h1 := valuation_le_one_of_isIntegral_integer S hx.1 hw
    have h2 := valuation_le_one_of_isIntegral_integer S hx.2 hw
    refine eq_one_of_one_le_mul_left h1 h2 (Eq.ge ?_)
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  · intro hx
    exact ⟨isIntegral_integer_of_valuation_le_one S fun w hw =>
        (hx w hw).le,
      isIntegral_integer_of_valuation_le_one S fun w hw =>
        (inv_mem hx w hw).le⟩
end GroundTheory.ProfCoh
