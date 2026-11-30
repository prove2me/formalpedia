-- Prove2me | solution 1 for GlobalTheory.IsRatioFamily.gs_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:00:28.244612+00:00
-- url     : https://prove2.me/submissions/eb2c2327-6029-4f3e-8485-c909027e8c4c

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_e4.hex_05.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_Theta1
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ConstantThetaDeformationZero
import Theorems.hex_c8.hex_6f.Thm_P2M_GlobalTheory_ThetaDeform_eval__scale_94417f4cde41
import Theorems.hex_c0.hex_32.Thm_GlobalTheory_ThetaDeform_gs_eval
import Theorems.hex_35.hex_94.Thm_GlobalTheory_IsRatioFamily_gs_eq
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open MvPolynomial
variable {X : Scheme.{0}} {R : Type} [CommRing R] {H : LB X} {m : ℕ}
variable {s : Fin (m + 1) → H.Sec} {i : Fin (m + 1)} {r : Fin (m + 1) → Γ(X, Out.nonzeroLocus (s i))}
namespace GlobalTheory
namespace IsRatioFamily
theorem _root_.solution (f : X ⟶ Sp R) (hr : IsRatioFamily s i r) {y : X} (hy : y ∈ Out.nonzeroLocus (s i))
    {k : H.ι} (hk : y ∈ H.U k) {F : MvPolynomial (Fin (m + 1)) R} {e : ℕ} (hF : F.IsHomogeneous e) :
    gs (𝟙 X) y _ (eval₂Hom (AbLaw.cst f (H.U k)) (fun j => (s j).f k) F) =
      gs (𝟙 X) y _ ((s i).f k) ^ e * gs (𝟙 X) y _ (eval₂Hom (AbLaw.cst f _) r F) := by
  rw [ThetaDeform.gs_eval f y _ hk, ThetaDeform.gs_eval f y _ hy, ← ThetaDeform.eval₂_scale _ _ _ hF]
  congr 1
  exact funext fun j => hr.gs_eq hy hk j
end IsRatioFamily
end GlobalTheory
