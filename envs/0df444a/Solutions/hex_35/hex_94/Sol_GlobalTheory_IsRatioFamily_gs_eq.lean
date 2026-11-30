-- Prove2me | solution 1 for GlobalTheory.IsRatioFamily.gs_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:43:39.283988+00:00
-- url     : https://prove2.me/submissions/78e33760-d27f-48f7-9c49-0532e0155178

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_e4.hex_05.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_Theta1
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ConstantThetaDeformationZero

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
theorem _root_.solution (hr : IsRatioFamily s i r) {y : X} (hy : y ∈ Out.nonzeroLocus (s i)) {k : H.ι}
    (hk : y ∈ H.U k) (j : Fin (m + 1)) :
    gs (𝟙 X) y _ ((s j).f k) = gs (𝟙 X) y _ (r j) * gs (𝟙 X) y _ ((s i).f k) := by
  have h : y ∈ Out.nonzeroLocus (s i) ⊓ H.U k := ⟨hy, hk⟩
  have e := congrArg (gs (𝟙 X) y _) (hr j k)
  rwa [gs_res _ y _ h, gs_mul _ y _ h, gs_res _ y _ h, gs_res _ y _ h] at e
end IsRatioFamily
end GlobalTheory
