-- Prove2me | solution 1 for GroundTheory.Global.units_le_ker_localSymbol_charField_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:04:53.66799+00:00
-- url     : https://prove2.me/submissions/8e325184-fe4c-441d-8bf4-dc6c6d5452f9

import Mathlib
import Definitions.hex_5d.hex_d6.Def_GroundTheory_GlobalFields_GlobalReciprocity_General
import Definitions.hex_02.hex_6d.Def_GroundTheory_GlobalFields_GlobalReciprocity_Frobenius
import Definitions.hex_3a.hex_2f.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassFieldLocal
import Definitions.hex_51.hex_6c.Def_GroundTheory_GlobalFields_ClassFieldConsequences_ConductorLocal
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_fb.hex_69.Def_GroundTheory_GlobalFields_Artin_InflationTower
import Definitions.hex_8b.hex_23.Def_GroundTheory_GlobalFields_Artin_OneDim
import Theorems.hex_3d.hex_3a.Thm_GroundTheory_Global_ramificationIdx_under_charField_eq_one_iff
import Theorems.hex_d7.hex_99.Thm_GroundTheory_Global_localConductorExponent_eq_zero_iff
import Theorems.hex_d1.hex_ac.Thm_GroundTheory_Global_unitsLevel_le_ker_localSymbol_iff
import Theorems.hex_9b.hex_48.Thm_GroundTheory_Global_unitsLevel_zero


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
namespace GroundTheory.Global
theorem _root_.solution :
    (Submonoid.ofClass (v.adicCompletionIntegers K)).units ≤
        (localSymbol (charField χ) v).ker ↔
      ∀ σ ∈ w.asIdeal.inertia Gal(L/K), χ σ = 1 := by
  rw [← ramificationIdx_under_charField_eq_one_iff χ v w,
    ← localConductorExponent_eq_zero_iff (charField χ) v (w.under (𝓞 (charField χ))),
    ← Nat.le_zero, ← unitsLevel_le_ker_localSymbol_iff, unitsLevel_zero]
end GroundTheory.Global
