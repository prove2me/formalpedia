-- Prove2me | solution 1 for GroundTheory.Global.conj_artinTerm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:07:41.608499+00:00
-- url     : https://prove2.me/submissions/be0fcd10-635d-4ae8-a19c-585c7e440d3e

import Mathlib
import Definitions.hex_6c.hex_cc.Def_GroundTheory_GlobalFields_Artin_MemInvariantsCompSubtypeIff
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_f7.hex_cf.Def_GroundTheory_GlobalFields_Artin_Series
import Theorems.hex_7c.hex_1b.Thm_GroundTheory_Global_localAverage_conj
import Theorems.hex_f3.hex_13.Thm_GroundTheory_Global_conj_absNorm_cpow_neg_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open IsDedekindDomain NumberField Filter Topology ComplexConjugate
open GroundTheory GroundTheory.Global
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
namespace GroundTheory.Global
theorem _root_.solution (f : Gal(L/K) → ℂ) (s : ℂ) (v : HeightOneSpectrum (𝓞 K)) (m : ℕ) :
    conj (artinTerm K L f (conj s) v m) = artinTerm K L (fun g => conj (f g)) s v m := by
  rw [artinTerm, artinTerm, map_div₀, map_mul, map_pow, conj_absNorm_cpow_neg_conj,
    localAverage_conj, map_natCast]
end GroundTheory.Global
