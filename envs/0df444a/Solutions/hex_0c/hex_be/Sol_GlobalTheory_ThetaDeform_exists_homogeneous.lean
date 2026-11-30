-- Prove2me | solution 1 for GlobalTheory.ThetaDeform.exists_homogeneous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:40:25.390677+00:00
-- url     : https://prove2.me/submissions/2c18e945-1c6c-4ac4-8c7e-7fc893ccd81d

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_e4.hex_05.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_Theta1
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ConstantThetaDeformationZero
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add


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
namespace ThetaDeform
theorem _root_.solution (i : Fin (m + 1)) (p : MvPolynomial (Fin (m + 1)) R) :
    ∀ᶠ d in Filter.atTop, ∃ F : MvPolynomial (Fin (m + 1)) R, F.IsHomogeneous d ∧ MvPolynomial.X i - 1 ∣ F - p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine Filter.Eventually.of_forall fun d => ⟨C a * MvPolynomial.X i ^ d,
      by simpa using (isHomogeneous_C _ a).mul (isHomogeneous_X_pow i d), ?_⟩
    rw [← mul_sub_one]
    exact (sub_one_dvd_pow_sub_one _ d).mul_left _
  | add p q hp hq =>
    filter_upwards [hp, hq] with d ⟨F, hF, e⟩ ⟨G, hG, e'⟩
    exact ⟨F + G, hF.add hG, by rw [add_sub_add_comm]; exact e.add e'⟩
  | mul_X p j hp =>
    obtain ⟨e, he⟩ := Filter.eventually_atTop.1 hp
    refine Filter.eventually_atTop.2 ⟨e + 1, fun d hd => ?_⟩
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    obtain ⟨F, hF, h⟩ := he d (by omega)
    exact ⟨F * MvPolynomial.X j, hF.mul (isHomogeneous_X _ j), by rw [← sub_mul]; exact h.mul_right _⟩
end ThetaDeform
end GlobalTheory
