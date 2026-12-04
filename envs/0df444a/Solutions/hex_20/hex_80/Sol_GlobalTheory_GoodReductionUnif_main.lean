-- Prove2me | solution 1 for GlobalTheory.GoodReductionUnif.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:29:04.528478+00:00
-- url     : https://prove2.me/submissions/c111feb6-1875-457e-b4fc-80bd47dc78d7

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_42.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SelfTorusExtensionCoordValuesEqOne
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HasBasisOfBasis
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_19.hex_da.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubTransfer
import Theorems.hex_2c.hex_2a.Thm_GlobalTheory_GoodReductionUnif_exists_baseChange
import Theorems.hex_48.hex_b1.Thm_GlobalTheory_exists_unif_abelianScheme


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.GoodReductionUnif
namespace GlobalTheory.GoodReductionUnif
theorem _root_.solution : Laws → Laws2 → (∀ (V : Type) [CommRing V] [IsDomain V] [IsLocalRing V], CDVR V → ∀ P : PolAV (Spec (CommRingCat.of V)), ∃ (A : PolAV (Spec (CommRingCat.of (FractionRing V)))) (D : DegData V (IsLocalRing.maximalIdeal V)), Nonempty (Unif (IsLocalRing.maximalIdeal V) D A P.A) ∧ Nonempty (PreU (IsLocalRing.maximalIdeal V) D.toPre A P.A)) := by
  intro hL _ V _ _ _ hV P
  obtain ⟨h₁, h₂, -⟩ := hV
  have : IsNoetherianRing V := inferInstance
  obtain ⟨A, eA, hA, w, hw⟩ := exists_baseChange hL.polBaseChange (jK V) P
  obtain ⟨D, rfl, hX, hU⟩ := exists_unif_abelianScheme hL.globalFns hL.secBaseChange hL.cube V
    (IsLocalRing.maximalIdeal V) P A eA hA ⟨w, hw⟩
  exact ⟨A, D, hU, ⟨selfPreU hL.globalFns _ D.toPre A eA hA w hw⟩⟩
end GlobalTheory.GoodReductionUnif
