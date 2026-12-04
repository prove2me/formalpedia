-- Prove2me | solution 1 for GlobalTheory.CoordSep.isCoordPt_iff_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:02:28.679936+00:00
-- url     : https://prove2.me/submissions/42ee5798-121c-424f-b0f4-ed86ebcdfe74

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecMInvariantEqBotOrUnivAtGeometricPoint
import Definitions.hex_7e.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSecValueIsUnit
import Definitions.hex_8f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfAssociated
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTheoremAndSectionsFiniteGrowthAbelianVariety
import Definitions.hex_a8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaCoordinatesExistUniqueSeparatePoints
import Theorems.hex_f7.hex_9b.Thm_GlobalTheory_CoordSep_value_unique
import Theorems.hex_6b.hex_4b.Thm_GlobalTheory_CoordSep_value_smul
import Theorems.hex_3f.hex_9f.Thm_GlobalTheory_CoordSep_exists_unit_frame
import Theorems.hex_fa.hex_c2.Thm_GlobalTheory_CoordSep_exists_rescale
import Theorems.hex_82.hex_96.Thm_GlobalTheory_CoordSep_isCoordPt_iff
import Theorems.hex_35.hex_28.Thm_GlobalTheory_CoordSep_IsThetaFam_exists_unit
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed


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
open GlobalTheory GlobalTheory.CoordSep
open GlobalTheory.ThetaCoord GlobalTheory.CommPairing GlobalTheory.GlobalLift GlobalTheory.VVRank
variable {S : Scheme.{0}} (P : PolAV S) {T : Over S}
variable {P}
namespace GlobalTheory.CoordSep
theorem _root_.solution (hG : GlobalFnsSt) [Subsingleton T.left] {k : ℕ} {I : Type} {x : I → (T ⟶ P.A)}
    {z : T ⟶ P.A} {v : I → Γ(T.left, ⊤)} (H : IsCoordPt P k x z v) (v' : I → Γ(T.left, ⊤)) :
    IsCoordPt P k x z v' ↔ ∃ u : Γ(T.left, ⊤)ˣ, ∀ i, v' i = u * v i := by
  have hk := H.1
  have hu := H.2.1
  rw [isCoordPt_iff P hk hu] at H ⊢
  obtain ⟨t, τ, ht, hτ, hv⟩ := H
  constructor
  · rintro ⟨t', τ', ht', hτ', hv'⟩
    obtain ⟨e, he⟩ := ht.exists_unit hG hk ht'
    obtain ⟨d, hd⟩ := exists_unit_frame P.isLB hτ hτ'
    exact ⟨d * e, fun i => by
      rw [Units.val_mul, _root_.mul_assoc]
      exact value_unique P.isLB (hv' i) (hd _ _ (value_smul P.isLB (he i) hτ (hv i)))⟩
  · rintro ⟨u, hu⟩
    obtain ⟨τ', hτ', h⟩ := exists_rescale hτ u
    exact ⟨t, τ', ht, hτ', fun i => hu i ▸ h _ _ (hv i)⟩
end GlobalTheory.CoordSep
