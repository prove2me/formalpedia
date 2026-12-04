-- Prove2me | solution 1 for GroundTheory.Global.artinL_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:59:15.370927+00:00
-- url     : https://prove2.me/submissions/13715132-67ad-40ee-8f38-ba3dc277dce2

import Mathlib
import Definitions.hex_6c.hex_cc.Def_GroundTheory_GlobalFields_Artin_MemInvariantsCompSubtypeIff
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_f7.hex_cf.Def_GroundTheory_GlobalFields_Artin_Series
import Theorems.hex_3c.hex_b1.Thm_GroundTheory_Global_artinL_add
import Theorems.hex_37.hex_84.Thm_GroundTheory_Global_artinL_neg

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
theorem _root_.solution (f₁ f₂ : Gal(L/K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    artinL K L (f₁ - f₂) s = artinL K L f₁ s / artinL K L f₂ s := by
  rw [sub_eq_add_neg, artinL_add _ _ hs, artinL_neg _ hs, div_eq_mul_inv]
end GroundTheory.Global
