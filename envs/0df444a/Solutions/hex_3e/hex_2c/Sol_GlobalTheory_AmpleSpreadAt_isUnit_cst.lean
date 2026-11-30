-- Prove2me | solution 1 for GlobalTheory.AmpleSpreadAt.isUnit_cst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:41:45.193938+00:00
-- url     : https://prove2.me/submissions/1a323273-e160-4f45-8536-0d72c3de4315

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_71.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsAffineOpenPreimageBasicOpen
import Definitions.hex_1c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelativeAmpleSpreadFromLocalization
import Theorems.hex_2f.hex_ed.Thm_GlobalTheory_SecSpread_spMap_appTop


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
open TopologicalSpace
open GlobalTheory GlobalTheory.AmpleSpreadAt
open GlobalTheory.SecSpread GlobalTheory.LBGerm
variable {R : Type} [CommRing R] {q : PrimeSpectrum R}
  {X X' : Scheme.{0}} {p : X ⟶ Sp R} {φ : X' ⟶ X} {π : X' ⟶ Sp (Localization.AtPrime q.asIdeal)}
namespace GlobalTheory.AmpleSpreadAt
theorem _root_.solution (hw : φ ≫ p = π ≫ spMap (algebraMap R (Localization.AtPrime q.asIdeal))) (z : X') {d : R}
    (hd : d ∈ q.asIdeal.primeCompl) : IsUnit (cst (φ ≫ p) z d) := by
  have hu : IsUnit (algebraMap R (Localization.AtPrime q.asIdeal) d) :=
    IsLocalization.map_units (Localization.AtPrime q.asIdeal) (⟨d, hd⟩ : q.asIdeal.primeCompl)
  rw [hw, cst, ← gs_pull π _ z ⊤ trivial]
  have e := congrArg (gs π z ⊤) (spMap_appTop (algebraMap R (Localization.AtPrime q.asIdeal)) d)
  refine (congrArg IsUnit e).mpr ?_
  rw [gs_eq π z ⊤ trivial]
  exact ((hu.map _).map _).map _
end GlobalTheory.AmpleSpreadAt
