-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.norm_coeffTerm_asIdeal_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:35:03.004787+00:00
-- url     : https://prove2.me/submissions/8a66c1b4-96f4-4099-8d48-db9b9a601639

import Mathlib
import Definitions.hex_72.hex_2f.Def_GroundTheory_GlobalFields_TateThesis_Nonvanishing
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_5f.hex_dc.Def_GroundTheory_GlobalFields_TateThesis_PrimeSumBounded
import Theorems.hex_1b.hex_94.Thm_GroundTheory_Global_HeckeCharacter_norm_coeffTerm_le
import Theorems.hex_72.hex_d8.Thm_GroundTheory_Global_one_lt_absNorm_asIdeal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Complex Topology Filter Set
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution {s : ℝ} (hs : 1 ≤ s) (v : HeightOneSpectrum (𝓞 K)) :
    ‖χ.coeffTerm (s : ℂ) v.asIdeal‖ ≤ (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := by
  refine (χ.norm_coeffTerm_le _).trans ?_
  have h1 : (1 : ℝ) ≤ Ideal.absNorm v.asIdeal := by
    exact_mod_cast (one_lt_absNorm_asIdeal v).le
  rw [ofReal_re]
  refine inv_anti₀ (by positivity) ?_
  calc (Ideal.absNorm v.asIdeal : ℝ) = (Ideal.absNorm v.asIdeal : ℝ) ^ (1 : ℝ) :=
        (Real.rpow_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 hs
end GroundTheory.Global.HeckeCharacter
