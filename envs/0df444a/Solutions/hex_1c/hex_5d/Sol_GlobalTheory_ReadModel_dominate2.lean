-- Prove2me | solution 1 for GlobalTheory.ReadModel.dominate2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T06:41:48.149973+00:00
-- url     : https://prove2.me/submissions/1348fad6-87ec-4e61-b720-ec53d536d80c

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_3b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsCompModel
import Definitions.hex_ee.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimEqSucc
import Definitions.hex_c4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonRefinementModels
import Definitions.hex_88.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPullback
import Definitions.hex_15.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArTopOfInduced
import Definitions.hex_39.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibPullback
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_6c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelMapSurjectiveBirationalStatement
import Definitions.hex_23.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqJAndIsClosed
import Definitions.hex_25.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointHeightOfInducedBundleStatement
import Definitions.hex_cf.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricDegreeOfInducedBundleStatement
import Definitions.hex_5f.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiPosIffOfInduced
import Definitions.hex_67.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPtHtShift
import Definitions.hex_b8.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArithmeticVarietyCover
import Theorems.hex_d4.hex_49.Thm_GlobalTheory_Member_DomFin_exists_dominating_fintype
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr
open CategoryTheory AlgebraicGeometry GlobalTheory GlobalTheory.TrueGeo GlobalTheory.ArInt ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.ProjVar
noncomputable section
open GlobalTheory GlobalTheory.ReadModel
namespace GlobalTheory.ReadModel
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (M M₁ : TrueGeo.Model Y), ∃ (P : TrueGeo.Model Y) (π : P.X ⟶ M.X) (ρ : P.X ⟶ M₁.X), π ≫ M.p = P.p ∧ P.j ≫ π = M.j ∧ ρ ≫ M₁.p = P.p ∧ P.j ≫ ρ = M₁.j := by
  intro F _ _ Y M M₁
  obtain ⟨P, π, h⟩ := GlobalTheory.Member.DomFin.exists_dominating_fintype F Y M Bool (fun b => bif b then M₁ else M)
  exact ⟨P, π false, π true, (h false).1, (h false).2, (h true).1, (h true).2⟩
end GlobalTheory.ReadModel
