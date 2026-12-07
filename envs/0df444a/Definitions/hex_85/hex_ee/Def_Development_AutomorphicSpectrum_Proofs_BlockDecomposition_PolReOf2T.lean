-- Prove2me | Definitions.hex_85.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolReOf2T
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolReOf2T
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:58:25.182737+00:00
-- url     : https://prove2.me/theorems/85ee52b0-b5c0-5d70-bc27-38964c245ee2
-- title:
--   Pol Re Of2 T
-- statement:
--   Definitions and structural lemmas for Pol Re Of2 T, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PolReOf2T.lean

import Mathlib
import Definitions.hex_e4.hex_81.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HoweMaximalTori_MaxSplit
import Definitions.hex_bc.hex_7f.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Inertof
import Definitions.hex_7a.hex_2c.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Vaceigen
import Definitions.hex_9f.hex_14.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasMain
import Definitions.hex_83.hex_20.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_EvlMain
import Definitions.hex_11.hex_e8.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SiegelTransport
import Definitions.hex_5d.hex_63.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_LinearAct
import Definitions.hex_81.hex_98.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_HypothesesAtTriple
import Definitions.hex_ea.hex_9e.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_Locpair
import Definitions.hex_e9.hex_ce.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LocpairU
import Definitions.hex_3b.hex_ac.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDict
import Definitions.hex_cb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyCompSideMulEq
import Definitions.hex_85.hex_24.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_ExistsFull
import Definitions.hex_3c.hex_90.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Kills0Of
import Definitions.hex_86.hex_62.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_KillInf
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_ThetaLifts_Reductions_ArchimedeanMatchedMapsCompare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.ThetaK
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKG PositivityTheory.ThKF PositivityTheory.HoweDualityUnitaryAlt
open scoped Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
end GlobalTheory.CompanionTheory.ThetaK
end


