-- Prove2me | solution 1 for GlobalTheory.TorsionZero.exists_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:59:07.380358+00:00
-- url     : https://prove2.me/submissions/1a9bbba2-cb8c-4b43-8623-ea84f9e725eb

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_NonemptyGradedAlgebraSubGrading
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_CardZerosOnTorsionCosetLe
import Theorems.hex_a2.hex_a9.Thm_GlobalTheory_AffinePointValues_appLE_specMap_fromSpec
import Theorems.hex_dd.hex_7f.Thm_GlobalTheory_AffinePointValues_fromSpec_comp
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Complex Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators Real
open GlobalTheory GlobalTheory.TorsionZero
variable {K : Type} [Field K] {X : Scheme.{0}}
namespace GlobalTheory.TorsionZero
theorem _root_.solution (p : X ⟶ Sp K) {U : X.Opens} (hU : IsAffineOpen U) (e : Γ(X, U) →+* K)
    (he : ∀ a, e (constFn p U a) = a) :
    ∃ z : Sp K ⟶ X, z ≫ p = 𝟙 _ ∧ ∃ h : ⊤ ≤ z ⁻¹ᵁ U, ∀ f, val z U h f = e f := by
  let φ : Γ(X, U) ⟶ CommRingCat.of K := CommRingCat.ofHom e
  refine ⟨Spec.map φ ≫ hU.fromSpec, ?_, fun q _ => hU.range_fromSpec.le ⟨_, rfl⟩, fun f =>
    congrArg (fun ψ => ψ.hom f) (AffinePointValues.appLE_specMap_fromSpec hU φ _)⟩
  rw [Category.assoc, AffinePointValues.fromSpec_comp hU p (fun _ _ => trivial), ← Spec.map_comp,
    ← Spec.map_id]
  congr 1
  ext1
  exact RingHom.ext he
end GlobalTheory.TorsionZero
