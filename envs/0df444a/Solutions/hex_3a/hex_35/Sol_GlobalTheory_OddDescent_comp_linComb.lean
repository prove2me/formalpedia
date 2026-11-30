-- Prove2me | solution 1 for GlobalTheory.OddDescent.comp_linComb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:04:49.556782+00:00
-- url     : https://prove2.me/submissions/8e26a203-7e8c-4079-b57d-23b072059dfc

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_65.hex_20.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsDescentOfIsReduced
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_d5.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsRigidifiedTwist
import Definitions.hex_15.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianSchemeIdPowFiniteEtaleSurjective
import Definitions.hex_9f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PullInvClsOfFibres
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.OddDescent
open CechPic
namespace GlobalTheory.OddDescent
theorem _root_.solution {S : Scheme.{0}} {A T T' : Over S} [GrpObj A] {n : ℕ} (u : T' ⟶ T)
    (y : Fin n → (T ⟶ A)) (a : Fin n → ℕ) : u ≫ Out.linComb y a = Out.linComb (fun i => u ≫ y i) a := by
  unfold Out.linComb
  let ψ : (T ⟶ A) →* (T' ⟶ A) :=
    { toFun := fun g => u ≫ g, map_one' := MonObj.comp_one u,
      map_mul' := fun g₁ g₂ => MonObj.comp_mul u g₁ g₂ }
  change ψ (List.ofFn fun i => y i ^ a i).prod = _
  rw [map_list_prod, List.map_ofFn]
  congr 2
  funext i
  exact MonObj.comp_pow (y i) (a i) u
end GlobalTheory.OddDescent
