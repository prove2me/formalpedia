-- Prove2me | solution 1 for GroundTheory.Global.ramificationIdx_under_charField_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:42.010752+00:00
-- url     : https://prove2.me/submissions/013567a9-729e-4292-bc8a-1e580e59b68a

import Mathlib
import Definitions.hex_5d.hex_d6.Def_GroundTheory_GlobalFields_GlobalReciprocity_General
import Definitions.hex_02.hex_6d.Def_GroundTheory_GlobalFields_GlobalReciprocity_Frobenius
import Definitions.hex_3a.hex_2f.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassFieldLocal
import Definitions.hex_51.hex_6c.Def_GroundTheory_GlobalFields_ClassFieldConsequences_ConductorLocal
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_fb.hex_69.Def_GroundTheory_GlobalFields_Artin_InflationTower
import Definitions.hex_8b.hex_23.Def_GroundTheory_GlobalFields_Artin_OneDim
import Theorems.hex_17.hex_b5.Thm_GroundTheory_Global_inertia_under_charField_eq_bot_iff
import Theorems.hex_e8.hex_e3.Thm_GroundTheory_Global_natCard_inertia


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField WithZero
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (χ : Gal(L/K) →* ℂˣ) (v : HeightOneSpectrum (𝓞 K))
  (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]
include v
namespace GroundTheory.Global
theorem _root_.solution :
    (w.under (𝓞 (charField χ))).asIdeal.ramificationIdx (𝓞 K) = 1 ↔
      ∀ σ ∈ w.asIdeal.inertia Gal(L/K), χ σ = 1 := by
  rw [← inertia_under_charField_eq_bot_iff χ w, ← natCard_inertia v (w.under (𝓞 (charField χ))),
    Subgroup.card_eq_one]
end GroundTheory.Global
