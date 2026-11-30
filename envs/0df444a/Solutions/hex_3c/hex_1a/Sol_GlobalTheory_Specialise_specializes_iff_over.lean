-- Prove2me | solution 1 for GlobalTheory.Specialise.specializes_iff_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:20:43.680192+00:00
-- url     : https://prove2.me/submissions/ce0e0c36-68e2-4691-b1de-0b0db17488dd

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_2b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueSpecializes
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Specialise
open GlobalTheory.Points GlobalTheory.AmpleSpan
open MonObj
variable {R K C : Type} [CommRing R] [Field K] [Field C] {i : R →+* K} {S : Scheme.{0}} {A : Over S}
  {hi : Function.Injective i} {ev : R →+* C} {b : Sp R ⟶ S} {sK : Sp K ⟶ S} {sC : Sp C ⟶ S}
namespace GlobalTheory.Specialise
theorem _root_.solution (hK : spMap i ≫ b = sK) (hC : spMap ev ≫ b = sC) (x : Over.mk sK ⟶ A)
    (y : Over.mk sC ⟶ A) : Specializes hi ev A.hom b x.left y.left ↔
      ∃ ξ : Over.mk (spMap (algebraMap R (LocAt ev)) ≫ b) ⟶ A,
        (Over.homMk (spMap (LocAt.emb hi ev)) ((spMap_spMap (LocAt.emb_algebraMap hi ev) b).trans hK) :
          Over.mk sK ⟶ Over.mk (spMap (algebraMap R (LocAt ev)) ≫ b)) ≫ ξ = x ∧
        (Over.homMk (spMap (LocAt.eval ev)) ((spMap_spMap (LocAt.eval_algebraMap ev) b).trans hC) :
          Over.mk sC ⟶ Over.mk (spMap (algebraMap R (LocAt ev)) ≫ b)) ≫ ξ = y :=
  ⟨fun ⟨ξ, h, hx, hy⟩ => ⟨Over.homMk ξ h, Over.OverMorphism.ext hx, Over.OverMorphism.ext hy⟩,
    fun ⟨ξ, hx, hy⟩ => ⟨ξ.left, Over.w ξ, congrArg CommaMorphism.left hx, congrArg CommaMorphism.left hy⟩⟩
end GlobalTheory.Specialise
