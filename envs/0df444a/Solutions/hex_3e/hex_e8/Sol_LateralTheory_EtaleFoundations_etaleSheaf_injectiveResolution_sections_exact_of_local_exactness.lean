-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.etaleSheaf_injectiveResolution_sections_exact_of_local_exactness
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:07:42.074151+00:00
-- url     : https://prove2.me/submissions/ee586f49-b957-4db7-a7d6-ec3109836b4d

import Definitions.hex_d5.hex_0e.Def_Development_EtaleCohomology_TateTwists_EtaleInjectiveResolutionSectionsLocallyExact
import Definitions.hex_6c.hex_2f.Def_Development_EtaleCohomology_TateTwists_EtaleSheafInjectiveResolutionInitialShortComplex
import Theorems.hex_a7.hex_f4.Thm_LateralTheory_EtaleFoundations_ResSecPf_exact_pos
import Theorems.hex_31.hex_0f.Thm_LateralTheory_EtaleFoundations_ResSecPf_subsing
import Theorems.hex_8e.hex_19.Thm_LateralTheory_EtaleFoundations_ResSecPf_part1
import Theorems.hex_ed.hex_39.Thm_LateralTheory_EtaleFoundations_ResSecPf_part2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.EtaleFoundations.ResSecPf
namespace LateralTheory.EtaleFoundations
theorem _root_.solution (hL : exact_loc) : LateralTheory.EtaleFoundations.EtaleInjectiveResolutionSectionsLocallyExact := by
  intro R _ F U
  refine ⟨part1 R F U, part2 R F U, ?_, fun n hn => subsing R F U n hn⟩
  intro m n k hn hm z hk hz
  exact hL R _ (exact_pos R F m n k hn hm hk) U z hz
end LateralTheory.EtaleFoundations
