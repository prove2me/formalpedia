-- Prove2me | solution 1 for GlobalTheory.Mem.Th.Realises.carY_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:47:44.499878+00:00
-- url     : https://prove2.me/submissions/8da139f3-3ea2-44cc-b0a8-4a2302c136cd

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
open GlobalTheory.Mem.Th.Realises
variable {θ : InfF D} {X : ThetaX D} {T : ThetaTied D X} {W : WeilTied D X T} {B : BesselTied D X T W}
  {Wf : WeilFun D W.ψ} {Tw : Tow D} {Rc : RecFun D θ W.ψ} (h : Realises B Wf Tw Rc)
include h
namespace GlobalTheory.Mem.Th.Realises
theorem _root_.solution (μ s i) : T.eChr (X.carY μ s i) = Rc.carY μ s i := by
  unfold ThetaX.carY RecFun.carY
  split_ifs
  · rw [map_mul, map_inv, h.chr, h.eta]
  · exact h.chr _ _
end GlobalTheory.Mem.Th.Realises
