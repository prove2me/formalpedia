-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Pt.norm_natCast_p
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T21:02:57.384645+00:00
-- url     : https://prove2.me/submissions/0d805bad-25a6-4b65-a1bb-a5229fc2efd6

import Mathlib
import Definitions.hex_57.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LabelSigBijective
import Definitions.hex_71.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PartnerPointIntegralModel
import Definitions.hex_28.hex_35.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FirstFormIffSecondForm
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
import Definitions.hex_57.hex_c8.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NaturalOfChartIndep
import Definitions.hex_b4.hex_1b.Def_Development_WeilBound_CoreStatements_AdicCompleteSpans_MinorC
import Definitions.hex_49.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginGenericFrameBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Rec.FinRd GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Pt
open scoped NormedField Valued
variable {p : ℕ} [hp : Fact p.Prime]
theorem _root_.solution : ‖((p : ℕ) : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  have h := PadicAlgCl.norm_extends (p := p) (p : ℚ_[p])
  rw [Padic.norm_p] at h
  rw [← h]
  congr 1
  try simp
