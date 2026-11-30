-- Prove2me | solution 1 for GlobalTheory.NonzeroClosedFibre.exists_restrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:07:08.604411+00:00
-- url     : https://prove2.me/submissions/2cc62dbb-6a98-4e91-8eb1-4cf88f1450da

import Mathlib
import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_a8.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LevelFrameOfLaws
import Definitions.hex_56.hex_33.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionOfIntegralSectionIsIntegralStatement
import Definitions.hex_0b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralDegenerationFamilyBaseChangeExtensionFieStatement
import Definitions.hex_94.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralFamilyLevelOne
import Definitions.hex_bd.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_VanishOfTermsVanish
import Definitions.hex_9e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralFamilyOfStrictMin
import Definitions.hex_83.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSectionsOfNonzeroSpecial
import Theorems.hex_9e.hex_02.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_secScal_of_sval
import Theorems.hex_60.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_sval_pullSec
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.NonzeroClosedFibre
namespace GlobalTheory.NonzeroClosedFibre
theorem _root_.solution {X Y : Scheme.{0}} {L : LB X} (hL : L.IsLB) (h : Y ⟶ X) (k : ℤ)
    (σ : LB.Sec (LB.LinComb L (K := Fin 1) (fun _ => 𝟙 X) (fun _ => k))) :
    ∃ s : LB.Sec (LB.LinComb L (K := Fin 1) (fun _ => h) (fun _ => k)),
      GeneratorPullback.SecScal L (fun _ : Fin 1 => h) (fun _ => k) s (fun _ : Fin 1 => 𝟙 X) (fun _ => k) σ h 1 := by
  have key : ∀ φ' : Fin 1 → (Y ⟶ X), (fun _ : Fin 1 => h ≫ 𝟙 X) = φ' →
      ∃ s : LB.Sec (LB.LinComb L φ' (fun _ => k)),
        GeneratorPullback.SecScal L φ' (fun _ => k) s (fun _ : Fin 1 => 𝟙 X) (fun _ => k) σ h 1 := by
    rintro _ rfl
    refine ⟨DVR.pullSec L (fun _ : Fin 1 => 𝟙 X) (fun _ => k) σ h,
      SectionScalarValuation.secScal_of_sval hL fun y J hJ => ?_⟩
    exact (SectionScalarValuation.sval_pullSec _ _ σ h _ y hJ).symm
  exact key _ (funext fun _ => Category.comp_id h)
end GlobalTheory.NonzeroClosedFibre
