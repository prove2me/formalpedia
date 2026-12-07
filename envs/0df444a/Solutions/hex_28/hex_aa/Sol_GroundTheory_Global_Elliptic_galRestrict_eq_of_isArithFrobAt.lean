-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.galRestrict_eq_of_isArithFrobAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:50.681489+00:00
-- url     : https://prove2.me/submissions/8dc5daea-fc18-4091-8c78-45d6f5acefc5

import Mathlib
import Definitions.hex_50.hex_1a.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassFieldModels
import Definitions.hex_6e.hex_e6.Def_GroundTheory_GlobalFields_ClassFieldConsequences_HilbertClassField
import Definitions.hex_78.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_Chebotarev
import Definitions.hex_fb.hex_69.Def_GroundTheory_GlobalFields_Artin_InflationTower
import Definitions.hex_8b.hex_23.Def_GroundTheory_GlobalFields_Artin_OneDim
import Definitions.hex_ac.hex_c1.Def_GroundTheory_GlobalFields_CompletionAtPlace_Inertia
import Definitions.hex_15.hex_31.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassFieldArtin
import Theorems.hex_4f.hex_2b.Thm_GroundTheory_Global_Elliptic_exists_isArithFrobAt_galRestrict
import Theorems.hex_0b.hex_b6.Thm_GroundTheory_Global_IsArithFrobAt_eq_of_inertia_eq_bot
import Theorems.hex_cd.hex_22.Thm_GroundTheory_Global_hilbertClassFieldArtinEquiv_mk0
import Theorems.hex_de.hex_f0.Thm_GroundTheory_Global_isUnramifiedEverywhere_hilbertClassField
import Theorems.hex_07.hex_c1.Thm_GroundTheory_Global_isUnramifiedIn_iff_ramificationIdx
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
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField IsDedekindDomain Module IntermediateField WeierstrassCurve GroundTheory.Arith.Abelian
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
namespace GroundTheory.Global.Elliptic
theorem _root_.solution {L : IntermediateField K ℂ} [NumberField L] [IsGalois K L]
    (hHL : hilbertClassField K ℂ ≤ L) (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] (σ : L ≃ₐ[K] L)
    (hσ : IsArithFrobAt (𝓞 K) σ w.asIdeal) :
    galRestrict hHL σ = hilbertClassFieldArtinEquiv K ℂ (primeClass v) := by
  obtain ⟨w', hw', h1⟩ := exists_isArithFrobAt_galRestrict hHL v w σ hσ
  rw [hilbertClassFieldArtinEquiv_mk0 K ℂ v w']
  have hram : w'.asIdeal.ramificationIdx (𝓞 K) = 1 :=
    (isUnramifiedIn_iff_ramificationIdx K (hilbertClassField K ℂ) v).1
      ((isUnramifiedEverywhere_hilbertClassField K ℂ).1 v) w' hw'
  have hI : w'.asIdeal.inertia (hilbertClassField K ℂ ≃ₐ[K] hilbertClassField K ℂ) = ⊥ := by
    rw [← Subgroup.card_eq_one, natCard_inertia v w', hram]
  exact IsArithFrobAt.eq_of_inertia_eq_bot hI h1 (IsArithFrobAt.arithFrobAt _ _ _)
end GroundTheory.Global.Elliptic
