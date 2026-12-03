-- Prove2me | Definitions.hex_e5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsChartLoc
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsChartLoc
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T07:45:42.37217+00:00
-- url     : https://prove2.me/theorems/e59b90ac-0cb6-50b2-a979-a05e4596a481
-- title:
--   Exists Chart Loc
-- statement:
--   Definitions and structural lemmas for Exists Chart Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsChartLoc.lean

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
namespace GlobalTheory.GenericPoints
open GlobalTheory.FieldBaseChange GlobalTheory.Points GlobalTheory.TuplePoint
section Clear
variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
abbrev resGen (G : Over (Sp R)) (L : LB G.left) (k : ℕ) :
    SecOver G.hom (LB.LinComb L (K := Fin 1) (fun _ => 𝟙 G.left) (fun _ => (k : ℤ))) →ₛₗ[algebraMap R K]
      SecOver (pullback.snd G.hom (spMap (algebraMap R K)))
        (LB.LinComb L (K := Fin 1) (fun _ => pullback.fst G.hom (spMap (algebraMap R K))) (fun _ => (k : ℤ))) :=
  pullOver L _ pullback.condition (fun _ => (Category.comp_id _).symm)
end Clear
section Frame
variable {R K : Type} [CommRing R] [IsLocalRing R] [Field K] {Y Z : Scheme.{0}} {L : LB Z}
end Frame
section Main
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)]
def ValsAt {V : Type} {Z : Scheme.{0}} {L : LB Z} (x : V → (Sp ℂ⟦X⟧ ⟶ Z)) (τ : V → L.ι → ℂ⟦X⟧) {j : ℕ}
    (σ : Out.H0 L j) (f : V → ℂ⸨X⸩) : Prop :=
  ∀ v jL, ⊤ ≤ x v ⁻¹ᵁ L.U jL →
    (algebraMap ℂ⟦X⟧ ℂ⸨X⸩) (valR (x v) (LB.wchart L (fun _ : Fin 1 => 𝟙 Z) (fun _ => jL)) (σ.f (fun _ => jL))) =
      f v * (algebraMap ℂ⟦X⟧ ℂ⸨X⸩) (τ v jL) ^ j
end Main
end GlobalTheory.GenericPoints


