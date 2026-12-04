-- Prove2me | solution 1 for GlobalTheory.CM.Compare.isFam_iff_isHomFam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:24:11.639573+00:00
-- url     : https://prove2.me/submissions/8526ea5c-5e03-42aa-8837-197361bc3a0d

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_f9.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_LinePeriodExponential
import Definitions.hex_7d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveLieCharacterOfAdjoinGenerator
import Definitions.hex_36.hex_06.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPosKeyArchAt
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_4a.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKroneckerCharIff
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_07.hex_92.Thm_GlobalTheory_GeomPointSections_PullRel_smul
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul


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
variable {R : Type} [CommRing R] {ω : R} {C : Ell H R ω} {T : PAT H (Sp R)} {D : Datum H} {L : Submodule (𝓞 E) D.La}
  {φ : L → (C.P.A ⟶ T.t.G)}
namespace GlobalTheory.CM.Compare
theorem _root_.solution (h : D.La → D.La → OK H) : IsFam C T h L φ ↔ LogarithmicDifferentialCharacter.IsHomFam C T.t L φ ∧
    ∀ a b : L, LamEq T.t.PP.L (φ a) (φ b) C.P.L (C.act.act (h a b)) (𝟙 C.P.A) :=
  ⟨fun ⟨a, b, c, d⟩ => ⟨⟨fun x => (a x).1, b, c, fun k x => (a x).2 k⟩, d⟩,
    fun ⟨a, d⟩ => ⟨fun x => ⟨a.hom x, fun k => a.lin k x⟩, a.add, a.smul, d⟩⟩
end GlobalTheory.CM.Compare
