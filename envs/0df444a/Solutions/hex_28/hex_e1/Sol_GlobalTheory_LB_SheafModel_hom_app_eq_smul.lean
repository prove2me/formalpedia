-- Prove2me | solution 1 for GlobalTheory.LB.SheafModel.hom_app_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:32:32.858258+00:00
-- url     : https://prove2.me/submissions/e43bd5ff-c15c-4b67-bed7-8b4ddfc59a24

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_cc.hex_23.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TwistingSheafQuasicoherentLocallyFree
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.LB GlobalTheory.LB.SheafModel
variable {X : Scheme.{0}} {L : LB X}
namespace GlobalTheory.LB.SheafModel
theorem _root_.solution {F : X.Modules} (φ : unitMod X ⟶ F) (V : X.Opens) (a : Γ(X, V)) :
    φ.app V a = a • F.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (φ.app ⊤ (1 : Γ(X, ⊤))) := by
  have h₁ : φ.app V ((unitMod X).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (1 : Γ(X, ⊤))) =
      F.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (φ.app ⊤ (1 : Γ(X, ⊤))) :=
    PresheafOfModules.naturality_apply φ.val (homOfLE (le_top : V ≤ ⊤)).op (1 : Γ(X, ⊤))
  have h₂ : ((unitMod X).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (1 : Γ(X, ⊤))) =
      (1 : Γ(X, V)) := map_one (resG X (le_top : V ≤ ⊤))
  rw [← h₁, h₂]
  have h₃ := (φ.val.app (op V)).hom.map_smul a (1 : Γ(X, V))
  have h₄ : a = a * 1 := (mul_one a).symm
  conv_lhs => rw [h₄]
  exact h₃
end GlobalTheory.LB.SheafModel
