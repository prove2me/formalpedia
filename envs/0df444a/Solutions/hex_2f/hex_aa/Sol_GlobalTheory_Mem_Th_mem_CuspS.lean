-- Prove2me | solution 1 for GlobalTheory.Mem.Th.mem_CuspS
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:49:40.794485+00:00
-- url     : https://prove2.me/submissions/71652184-955e-438b-a164-96cff67cc210

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_21.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_OmegaUpDownForms
import Definitions.hex_0c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemberDatumOfFlagTie
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqNegOfCommute
import Definitions.hex_4a.hex_23.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSubmoduleThetaFunctions
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Definitions.hex_0f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsFundamentalDomainOfHaar
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_05.hex_9d.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_NotHasInfExpThird
import Definitions.hex_cb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsInfFamFamily
import Definitions.hex_5d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiagSingleSingle
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Theorems.hex_f9.hex_93.Thm_GlobalTheory_Mem_Th_CuspS_le
import Theorems.hex_7a.hex_a2.Thm_GlobalTheory_AutFunCompare_isCuspFun_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Th
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem solution (h : FormSub D) {θ : InfF D} (hθ : IsInfFam θ) {V : HSp D} {φ : GA D V → ℂ} :
    φ ∈ CuspS θ V ↔ IsCuspForm θ V φ := by
  refine ⟨fun hφ => ?_, fun hφ => Submodule.subset_span hφ⟩
  have h1 := (h θ hθ V φ).1 (CuspS_le θ V hφ)
  refine ⟨h1, (GlobalTheory.AutFunCompare.isCuspFun_iff V φ h1.cont h1.left).2 ?_⟩
  exact (Submodule.span_le.2 fun g hg => (GlobalTheory.AutFunCompare.isCuspFun_iff V g hg.1.cont hg.1.left).1 hg.2 :
    CuspS θ V ≤ GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.cuspidal D.sp.cm V) hφ
