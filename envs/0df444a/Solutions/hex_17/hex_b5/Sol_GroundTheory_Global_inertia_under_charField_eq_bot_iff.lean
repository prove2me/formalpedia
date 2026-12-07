-- Prove2me | solution 1 for GroundTheory.Global.inertia_under_charField_eq_bot_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:58:06.640769+00:00
-- url     : https://prove2.me/submissions/b21eac92-7eb2-439d-899b-40901287c6f2

import Mathlib
import Definitions.hex_5d.hex_d6.Def_GroundTheory_GlobalFields_GlobalReciprocity_General
import Definitions.hex_02.hex_6d.Def_GroundTheory_GlobalFields_GlobalReciprocity_Frobenius
import Definitions.hex_3a.hex_2f.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassFieldLocal
import Definitions.hex_51.hex_6c.Def_GroundTheory_GlobalFields_ClassFieldConsequences_ConductorLocal
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_fb.hex_69.Def_GroundTheory_GlobalFields_Artin_InflationTower
import Definitions.hex_8b.hex_23.Def_GroundTheory_GlobalFields_Artin_OneDim
import Theorems.hex_dc.hex_98.Thm_GroundTheory_Global_restrictNormalHom_eq_one_iff
import Theorems.hex_75.hex_83.Thm_GroundTheory_Global_map_inertia_restrictNormalHom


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
    (w.under (𝓞 (charField χ))).asIdeal.inertia (charField χ ≃ₐ[K] charField χ) = ⊥ ↔
      ∀ σ ∈ w.asIdeal.inertia Gal(L/K), χ σ = 1 := by
  rw [HeightOneSpectrum.under_asIdeal,
    ← map_inertia_restrictNormalHom (F := charField χ) w.asIdeal,
    Subgroup.map_eq_bot_iff]
  refine ⟨fun h σ hσ ↦ (restrictNormalHom_eq_one_iff χ σ).1 (h hσ),
    fun h σ hσ ↦ (restrictNormalHom_eq_one_iff χ σ).2 (h σ hσ)⟩
end GroundTheory.Global
