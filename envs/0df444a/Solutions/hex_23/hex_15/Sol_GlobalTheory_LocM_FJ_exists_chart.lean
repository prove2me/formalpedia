-- Prove2me | solution 1 for GlobalTheory.LocM.FJ.exists_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:43:58.640425+00:00
-- url     : https://prove2.me/submissions/43e40d29-7981-47f8-b542-688f93b74fc2

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_ea.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonnegAdmissibleIffPositiveDefinite
import Definitions.hex_c6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProperToroidalModelStructureMap
import Definitions.hex_27.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsUniqueIsVal
import Definitions.hex_63.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDiscreteValuationRingIntO
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartExtensionHolds
import Definitions.hex_fa.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartFrameMoveHolds
import Definitions.hex_72.hex_93.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsUniqueH0Section
import Definitions.hex_d6.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsArcBasisBaseChange
import Definitions.hex_46.hex_45.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsAbsoluteValueOfIsDiscreteValuationRing
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_dc.hex_de.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoefSetNonemptyOfNonneg
import Theorems.hex_12.hex_c7.Thm_GlobalTheory_LocM_FJ_DVF_isAdicComplete
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_69.hex_88.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Model_hasArcData_iff
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam
open GlobalTheory.Toroidal
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory.ArcQ (Wit LieImg ArcBasis)
open GlobalTheory.IndefiniteRowSideFullHecke.SectionsThroughEpsilonPoints (EpsPt IsLetters)
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.FJ
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
variable {l : Level H} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {A : Type} [CommRing A] [IsDomain A]
variable {p : ℕ} {W : ValuationSubring ℂ} {F : DVF p}
namespace GlobalTheory.LocM.FJ
theorem _root_.solution {Xo : Moduli Dw l} {Y : Model Xo c (c.V W).subtype} (hY : Y.N4) {b : c.V W →+* F.O}
    (a : ArcIn Dw l (c.V W).subtype F.O b) :
    ∃ (ϖ : F.O) (χ : Sp (PowerSeries F.O) ⟶ Y.X), Irreducible ϖ ∧ IsArcChart Y a ϖ χ ∧ Nonempty (Wit Y a χ) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible F.O
  obtain ⟨χ, hχ, -⟩ := hY F.O b ϖ a (Or.inr ⟨inferInstance, hϖ, F.isAdicComplete hϖ⟩)
  exact ⟨ϖ, χ, hϖ, (hχ χ).1 rfl, (Y.hasArcData_iff _ _ _ _ _).1 ((hχ χ).1 rfl).2.2.2⟩
end GlobalTheory.LocM.FJ
