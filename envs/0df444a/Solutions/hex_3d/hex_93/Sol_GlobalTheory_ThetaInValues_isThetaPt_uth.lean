-- Prove2me | solution 1 for GlobalTheory.ThetaInValues.isThetaPt_uth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:29:54.973068+00:00
-- url     : https://prove2.me/submissions/5989dcc4-8641-4446-a02c-2e13bde466d1

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_1d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPtEqUnitMulTh
import Definitions.hex_13.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MulqLawsStatement
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_51.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEquivOfIsPushout
import Definitions.hex_d8.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPowerSectionOfChartFunctions
import Theorems.hex_04.hex_0c.Thm_GlobalTheory_ThetaInValues_isUnit_natCast
import Theorems.hex_ce.hex_66.Thm_GlobalTheory_ThetaInValues_isCoordPt_uth
import Theorems.hex_49.hex_74.Thm_GlobalTheory_GlobalLift_exists_section
import Theorems.hex_58.hex_d9.Thm_GlobalTheory_ThetaCoord_isThetaPtOver_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.ThetaInValues
open ThetaCompare
open ThetaCompare CommPairing
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
  {N : NumD F} (ν : NumOf D F N) (y : (TF (R := R) F).left)
namespace GlobalTheory.ThetaInValues
theorem _root_.solution (hG : GlobalFnsSt) {m : ℕ} (hm : Odd m) (hF : (m : F) ≠ 0) {Ix : Type} {b : Ix → N.A}
    (hb : ∀ i, b i ^ m ^ 2 = 1) :
    IsThetaPt D.P m (T := TF (R := R) F) (fun i => ν.eA (b i)) fun i => fnOf (N.uth m (b i) 1) := by
  refine ⟨hm, isUnit_natCast hF, fun p => ⟨⊤, trivial, ?_⟩⟩
  have : Subsingleton (TF (R := R) F).left := inferInstanceAs (Subsingleton (PrimeSpectrum F))
  obtain ⟨h, hh⟩ := GlobalLift.exists_section (T := TF (R := R) F) (V := ⊤) (p := p) trivial
  have hi : overResι (T := TF (R := R) F) ⊤ ≫ h = 𝟙 _ := by
    haveI : Mono (overResι (T := TF (R := R) F) ⊤) :=
      Over.mono_of_mono_left _ (hk := inferInstanceAs (Mono (⊤ : (TF (R := R) F).left.Opens).ι))
    rw [← cancel_mono (overResι (T := TF (R := R) F) ⊤), Category.assoc, hh, Category.comp_id, Category.id_comp]
  have H := isCoordPt_uth ν hG hm hF hb 1
  rw [map_one] at H
  obtain ⟨-, -, th, s₁, α, τ, U, s₂, a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ := H
  exact ThetaCoord.isThetaPtOver_pull D.P ⟨th, s₁, α, τ, U, s₂, _, 1, a₁, a₂, a₃, a₄, a₅, a₆, a₇,
    fun i => (_root_.one_mul _).symm⟩ _ h hi
end GlobalTheory.ThetaInValues
