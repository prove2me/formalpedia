-- Prove2me | solution 1 for GlobalTheory.CM.Compare.ellMap_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T17:43:20.77415+00:00
-- url     : https://prove2.me/submissions/1f1d4fd3-f785-49ee-9963-3876e9e87d38

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_f9.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_LinePeriodExponential
import Definitions.hex_7d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveLieCharacterOfAdjoinGenerator
import Definitions.hex_36.hex_06.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPosKeyArchAt
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_4a.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKroneckerCharIff
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
theorem _root_.solution (C' : Ell H R' ω') (C : Ell H R ω) (f : R →+* R') (φ : C'.P.A.left ⟶ C.P.A.left) :
    EllMap C' C f φ ↔ LogarithmicDifferentialCharacter.IsCurveFibre f C C' φ :=
  ⟨fun ⟨a, b, c, d⟩ => ⟨a.symm, b, d, c⟩, fun ⟨a, b, c, d⟩ => ⟨a.symm, b, d, c⟩⟩
end GlobalTheory.CM.Compare
