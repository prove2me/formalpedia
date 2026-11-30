-- Prove2me | solution 1 for GlobalTheory.TorusInvariance.exists_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T07:41:20.805248+00:00
-- url     : https://prove2.me/submissions/79c201fd-ec74-4ceb-bf65-c4b42346312f

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_19.hex_53.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsAddEquivOfSplitTorusIso
import Definitions.hex_fe.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PulledComparisonEven
import Definitions.hex_eb.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TripleProductPointCompProjection
import Definitions.hex_5a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceOfSection
import Definitions.hex_ae.hex_82.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ComparisonTorusInvariant
import Theorems.hex_6d.hex_49.Thm_GlobalTheory_TorusInvariance_pullTop_comp
import Theorems.hex_cc.hex_b5.Thm_GlobalTheory_existsUnique_character_of_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory
open GlobalTheory.TorusInvariance
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X] {H : Over S}
namespace GlobalTheory.TorusInvariance
theorem _root_.solution [ConnectedSpace H.left] (ρ : Γ((splitTorus S X ⊗ H).left, ⊤)ˣ)
    (h : ∀ (Z : Over S) (t t' : Z ⟶ splitTorus S X) (y : Z ⟶ H),
      pullTop (lift (t * t') y) ρ = pullTop (lift t y) ρ * pullTop (lift t' y) ρ) :
    ∃ χ : X, ∀ (Z : Over S) (t : Z ⟶ splitTorus S X) (y : Z ⟶ H),
      pullTop (lift t y) ρ = pullTop t (charUnit S X χ) := by
  obtain ⟨χ, hχ, -⟩ := existsUnique_character_of_mul S X H ρ
    (fun Z t t' y => congrArg Units.val (h Z t t' y))
  refine ⟨χ, fun Z t y => ?_⟩
  have e : ρ = pullTop (fst (splitTorus S X) H) (charUnit S X χ) := Units.ext hχ
  rw [e, pullTop_comp, lift_fst]
end GlobalTheory.TorusInvariance
