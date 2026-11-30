-- Prove2me | solution 1 for PositivityTheory.HtPt.Rg.tens_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:43:49.103132+00:00
-- url     : https://prove2.me/submissions/b4696867-c70b-44c9-a7f3-e9ead2389884

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_42.hex_3f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsFinFlatSub
import Definitions.hex_54.hex_23.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__QuotientByFiniteFlatStatement_f78b19e861f50157
import Definitions.hex_77.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__ZarhinStatement_5859ff56c184faee
import Definitions.hex_52.hex_a3.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateDatumStatement
import Definitions.hex_65.hex_aa.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_OrdinaryCurveStatement
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_d4.hex_24.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RgProd
import Definitions.hex_4e.hex_c2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RgAmple
import Definitions.hex_60.hex_6e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_IsAbFactorTens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rg
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
namespace PositivityTheory.HtPt.Rg
theorem _root_.solution {X Y : Type} {M M₁ : Submodule R (X → C)} {M' M₁' : Submodule R (Y → C)}
    (h : M ≤ M₁) (h' : M' ≤ M₁') : tens M M' ≤ tens M₁ M₁' := by
  refine Submodule.span_mono ?_
  rintro _ ⟨g, hg, k, hk, rfl⟩
  exact ⟨g, h hg, k, h' hk, rfl⟩
end PositivityTheory.HtPt.Rg
