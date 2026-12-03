-- Prove2me | solution 1 for GlobalTheory.weilQk_existsUnique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:29:10.688872+00:00
-- url     : https://prove2.me/submissions/577825b5-0ebc-4fc2-bd71-0e5d3a8d307d

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_f2.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ClosedPointWeilPower
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Definitions.hex_cf.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_WeilQkPairingExistsUniqueTorus
import Theorems.hex_76.hex_24.Thm_GlobalTheory_QkPairing_exists_ratio
import Theorems.hex_c8.hex_80.Thm_GlobalTheory_QkPairing_weil_of_ratio
import Theorems.hex_34.hex_15.Thm_GlobalTheory_QkPairing_weil_unique
import Theorems.hex_07.hex_6a.Thm_GlobalTheory_QkPairing_ratio_tor
import Theorems.hex_0b.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_H1_ClosedPointWeilPower_weil_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
namespace GlobalTheory
theorem _root_.solution : LL → AllD fun {R} _ _ {I} D F _ _ => ∀ (k : ℕ), 1 ≤ k → ∀ p p' : QkPt D.toPre F k, (∃! ζ : Fˣ, WeilQkIs D.toPre F k p p' ζ) ∧ ∀ t, p.y = 0 → IsTor t p.g → WeilQkIs D.toPre F k p p' (t (Multiplicative.ofAdd p'.y)).val := by
  intro hL R _ _ _ I _ D F _ _ _ k hk p p'
  obtain ⟨ζ, hζ⟩ := GlobalTheory.QkPairing.exists_ratio p p'
  have hW := GlobalTheory.QkPairing.weil_of_ratio hL.1.globalFns p p' hζ
  refine ⟨⟨ζ, hW, fun ζ' h => Units.ext (GlobalTheory.QkPairing.weil_unique hL.1.globalFns hL.2.1.secTwist D.tau_bimult hk p p' h hW)⟩,
    fun t hy ht => ?_⟩
  rw [← GlobalTheory.QkPairing.ratio_tor p p' t hy ht hζ]; exact hW
end GlobalTheory
