-- Prove2me | Definitions.hex_85.hex_1a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_DiagonalLagrangianIntegralSiegelParabolicTransfoAlt
-- name    : Development_WeilBound_ThetaLifts_Reductions_WeilPairs_DiagonalLagrangianIntegralSiegelParabolicTransfoAlt
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T06:48:52.00541+00:00
-- url     : https://prove2.me/theorems/851a7f71-b5c7-58da-ace9-7b961920d61b
-- title:
--   Diagonal Lagrangian Integral Siegel Parabolic Transfo Alt
-- statement:
--   Definitions and structural lemmas for Diagonal Lagrangian Integral Siegel Parabolic Transfo Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/DiagonalLagrangianIntegralSiegelParabolicTransfoAlt.lean

import Mathlib
import Definitions.hex_bd.hex_5d.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_DiagonalLagrangianIntegralSiegelParabolicTransfoBis
import Definitions.hex_99.hex_c5.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LamFormula
import Definitions.hex_5b.hex_2b.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ProjFacts
import Definitions.hex_94.hex_3c.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SymplOHF
import Definitions.hex_b6.hex_00.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_MapHaar
import Definitions.hex_c0.hex_7a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SchAFacts
import Definitions.hex_f2.hex_f3.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ParsevalPol
import Definitions.hex_e6.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaTransformEqOrientedThetaFunctionCM
import Definitions.hex_0b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAddCharIsStandardCharOfAdmissibleCM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
namespace PositivityTheory.ThKW.PhaseFourierInjectivity
open PositivityTheory.ThKW.ModulusFactorDefinition PositivityTheory.ThKW.ModulusDerivativeNormalisation PositivityTheory.ThKW.LagrangianIntegralFactorisation GlobalTheory.ThetaTransform
end PositivityTheory.ThKW.PhaseFourierInjectivity
end


