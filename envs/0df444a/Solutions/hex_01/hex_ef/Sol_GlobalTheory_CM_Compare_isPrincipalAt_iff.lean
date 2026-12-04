-- Prove2me | solution 1 for GlobalTheory.CM.Compare.isPrincipalAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:57:24.917152+00:00
-- url     : https://prove2.me/submissions/91699f73-d31d-4f8d-8a67-d677a298bc68

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_f9.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_LinePeriodExponential
import Definitions.hex_7d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveLieCharacterOfAdjoinGenerator
import Definitions.hex_36.hex_06.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPosKeyArchAt
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_4a.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKroneckerCharIff
import Theorems.hex_f1.hex_9f.Thm_GlobalTheory_CM_Compare_eigenvalue_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.Compare
open GlobalTheory.IndefiniteRowSideFullHecke
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {R R' : Type} [CommRing R] [CommRing R'] {ω : R} {ω' : R'}
namespace GlobalTheory.CM.Compare
theorem _root_.solution (C : Ell H R ω) (s : R →+* ℂ) : C.IsPrincipalAt s ↔ LogarithmicDifferentialCharacter.IsPrincipalAt C s := by
  refine forall₄_congr fun Q φ _ u => exists_congr fun c => and_congr_right fun _ => forall_congr' fun z =>
    iff_congr Iff.rfl ?_
  rcases eigenvalue_eq C s with e | e
  · rw [e]
  · rw [e]
    constructor <;> rintro ⟨m, n, rfl⟩ <;> exact ⟨m + n, -n, funext fun _ => by push_cast; ring⟩
end GlobalTheory.CM.Compare
