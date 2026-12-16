-- Prove2me | Definitions.hex_49.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginGenericFrameBound
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginGenericFrameBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:05:15.290485+00:00
-- url     : https://prove2.me/theorems/4944a96f-e12c-5b51-9558-e26fab9fce01
-- title:
--   Root Origin Generic Frame Bound
-- statement:
--   Definitions and structural lemmas for Root Origin Generic Frame Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootOriginGenericFrameBound.lean

import Mathlib
import Definitions.hex_57.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LabelSigBijective
import Definitions.hex_71.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PartnerPointIntegralModel
import Definitions.hex_28.hex_35.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FirstFormIffSecondForm
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
import Definitions.hex_57.hex_c8.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NaturalOfChartIndep
import Definitions.hex_b4.hex_1b.Def_Development_WeilBound_CoreStatements_AdicCompleteSpans_MinorC
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_48.hex_a6.Thm_GlobalTheory_Algebraise_Rel_mem_iff
import Theorems.hex_bd.hex_4b.Thm_GlobalTheory_CMLattice_mem_iff
import Theorems.hex_4c.hex_96.Thm_GlobalTheory_ConstLie_Tr_inj
import Theorems.hex_06.hex_30.Thm_GlobalTheory_Ex_OneGen_UnivBasis_inj
import Theorems.hex_90.hex_48.Thm_GlobalTheory_FlagBundle_Fr_mem_iff
import Theorems.hex_ea.hex_e4.Thm_GlobalTheory_KeyKa_KosBasis_mem_iff
import Theorems.hex_86.hex_7b.Thm_GlobalTheory_SecRingIso_mem_iff
import Theorems.hex_f6.hex_db.Thm_GlobalTheory_UnifCompare_mem_iff
import Theorems.hex_bd.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_inj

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
namespace GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Pt
section Val
variable {V K : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K] [Algebra V K]
  [IsFractionRing V K] {N : Type} [NormedField N]
end Val
section Loc
open scoped NormedField Valued
variable {p : ℕ} [hp : Fact p.Prime]
variable (L : IntermediateField ℚ_[p] (PadicAlgCl p))
theorem unitBall : GlobalTheory.BK.IsUnitBall 𝒪[L] L where
  inj := Subtype.val_injective
  mem_range_iff x := ⟨fun ⟨y, h⟩ => h ▸ Valued.integer.mem_iff.1 y.2, fun h => ⟨⟨x, Valued.integer.mem_iff.2 h⟩, rfl⟩⟩
attribute [local instance] unitBall
end Loc
section Main
variable {p : ℕ} [hp : Fact p.Prime]
end Main
end GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Pt
namespace GlobalTheory.CompanionTheory.Ar.Rec.FinRd
end GlobalTheory.CompanionTheory.Ar.Rec.FinRd


