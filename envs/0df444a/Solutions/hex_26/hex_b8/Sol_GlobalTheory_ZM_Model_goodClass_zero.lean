-- Prove2me | solution 1 for GlobalTheory.ZM.Model.goodClass_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:35:33.897032+00:00
-- url     : https://prove2.me/submissions/6de624d1-1124-46b5-b5c5-446875ef3a2e

import Mathlib
import Definitions.hex_d1.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_GoodClass
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_10.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBPull
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_71.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_NotGoodClassZeroSucc
import Theorems.hex_6f.hex_14.Thm_GlobalTheory_ZM_Model_shape_prim_of_dim_zero
import Theorems.hex_97.hex_e4.Thm_GlobalTheory_hasTh_iff_of_tmap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.Model
open Out.Inh
variable {o : Type} [CommRing o] {S S' : Scheme.{0}} {k : ℕ}
namespace GlobalTheory.ZM.Model
theorem _root_.solution {N : ℕ} (hN : Odd N) {J : Type} (b : TBase o (N ^ 2)) (em : o →+* ℂ) (Mat κ) (w w' : J) :
    GoodClass (g := 0) (b := b) em (fun _ => True) Mat κ w w' 0 where
  iso := fun _ _ _ _ => trivial
  shape := fun t _ => shape_prim_of_dim_zero t Mat κ w w'
  fam := ⟨1, fun _ => Set.univ, fun _ _ _ => 1, fun _ => ⟨isOpen_univ, isPreconnected_univ,
      fun _ => differentiableOn_const _, fun _ _ => ⟨⟨zeroObj J b _, trivial, zero_hasTh hN b em _ _⟩,
        (Set.toFinite _).countable⟩⟩,
    fun t _ => ⟨0, 0, trivial, (GlobalTheory.hasTh_iff_of_tmap o 0 N J b _ (spMap em) (zeroObj J b _) _ (spMap em) t (𝟙 _) ℂ _ _
      (tmap_zero _ t _)).2 (zero_hasTh hN b em _ _)⟩⟩
end GlobalTheory.ZM.Model
