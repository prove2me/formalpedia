-- Prove2me | solution 1 for GlobalTheory.PDForm.rel_total_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:51:00.26928+00:00
-- url     : https://prove2.me/submissions/c6c1d1d6-99cc-4dd0-97eb-e5729529a822

import Mathlib
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineForgetFormsBijectiveSiteAndPairsStatement
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatibleFormsCochainsEqDeRhamCochainsSmoothLifStatement
import Definitions.hex_33.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftRestrictionBijectiveLowDegreesStatement
import Definitions.hex_43.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineCechDeRhamRelationsTotalDetectZero
import Theorems.hex_dc.hex_1a.Thm_GlobalTheory_PDForm_crystallineCechDeRham_degreeOne_relation_total
import Theorems.hex_39.hex_b6.Thm_GlobalTheory_PDForm_crystallineCechDeRham_degreeTwo_relation_total

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PDForm
universe u
namespace GlobalTheory.PDForm
theorem _root_.solution : (∀ (D : Data) (Λ : Lift D), (∀ c, ∃ h, Λ.Rel1 c h) ∧ (∀ h, ∃ c, Λ.Rel1 c h) ∧
    ∀ c h, Λ.Rel1 c h → (c = 0 ↔ h = 0)) ∧ ∀ (D : Data) (Λ : Lift D), (∀ c, ∃ h, Λ.Rel2 c h) ∧
    (∀ h, ∃ c, Λ.Rel2 c h) ∧ ∀ c h, Λ.Rel2 c h → (c = 0 ↔ h = 0) :=
  ⟨crystallineCechDeRham_degreeOne_relation_total, crystallineCechDeRham_degreeTwo_relation_total⟩
end GlobalTheory.PDForm
