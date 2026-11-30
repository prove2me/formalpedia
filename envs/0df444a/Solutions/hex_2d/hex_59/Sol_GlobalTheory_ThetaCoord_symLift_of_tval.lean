-- Prove2me | solution 1 for GlobalTheory.ThetaCoord.symLift_of_tval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T20:23:23.694169+00:00
-- url     : https://prove2.me/submissions/ade22ce8-aff4-45d5-8865-d9fadf1d1ae6

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_bd.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfLocalOnBase
import Definitions.hex_af.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsCommVOfLe
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SymmetricLiftOddOrderExistsUnique
import Definitions.hex_a3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ThetaGrpActsLinearly
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_65.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SpanEqTopOfFunctionals
import Definitions.hex_7f.hex_70.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ExistsGeneratorOfIsField
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Theorems.hex_c8.hex_c1.Thm_GlobalTheory_GlobalLift_val_powGen
import Theorems.hex_36.hex_d7.Thm_GlobalTheory_GlobalLift_val_symGen
import Theorems.hex_37.hex_c6.Thm_GlobalTheory_SymLiftOdd_id_eq_lift
import Theorems.hex_5f.hex_c4.Thm_GlobalTheory_SymLiftOdd_val_powGen
import Theorems.hex_45.hex_a2.Thm_GlobalTheory_SymLiftOdd_val_symGen
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaCoord
open CommPairing GlobalLift VVRank
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {T T' : Over S} {k : ℤ}
namespace GlobalTheory.ThetaCoord
theorem _root_.solution (hL : L.IsLB) {n : ℕ} {x : T ⟶ A} {θ : ThetaGrp A L k T} (hx : θ.pt = x)
    {ν : LB.Gen (negLB A L k T)} (hν : ν.IsGen)
    (h₁ : ∀ (T' : Over S) (π : T' ⟶ T) (z : T'.left) (J), Good L z J → ∀ p : T' ⟶ A,
      ∏ j ∈ Finset.range n, tval θ (lift π ((π ≫ x) ^ j * p)).left z J = 1)
    (h₂ : ∀ (T' : Over S) (π : T' ⟶ T) (z : T'.left) (J), Good L z J → ∀ p : T' ⟶ A,
      tval θ (lift π ((π ≫ x)⁻¹ * p)).left z J * nval ν (lift π p).left z J *
        (tval θ (lift π p⁻¹).left z J * (nval ν (lift π ((π ≫ x)⁻¹ * p)).left z J)⁻¹) = 1) :
    SymLift A L k n x θ := by
  refine ⟨hx, corr_of_val hL fun y J hJ => ?_, ν, hν, corr_of_val hL fun y J hJ => ?_⟩
  · rw [val_one, SymLiftOdd.id_eq_lift]
    exact (SymLiftOdd.val_powGen θ n hx hJ _).trans (h₁ _ _ y J hJ _)
  · rw [val_one, SymLiftOdd.id_eq_lift]
    exact (SymLiftOdd.val_symGen θ ν hx hJ _).trans (h₂ _ _ y J hJ _)
end GlobalTheory.ThetaCoord
