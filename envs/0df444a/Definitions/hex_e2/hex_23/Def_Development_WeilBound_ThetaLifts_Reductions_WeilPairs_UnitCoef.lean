-- Prove2me | Definitions.hex_e2.hex_23.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_UnitCoef
-- name    : Development_WeilBound_ThetaLifts_Reductions_WeilPairs_UnitCoef
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T13:59:23.991676+00:00
-- url     : https://prove2.me/theorems/e22359cf-6f70-5262-b977-2383e4182dda
-- title:
--   Unit Coef
-- statement:
--   Definitions and structural lemmas for Unit Coef, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/UnitCoef.lean

import Mathlib
import Definitions.hex_8b.hex_b2.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_DCdE
import Definitions.hex_4b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurLemmaHeisenbergCommutingThetaOperator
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
open PositivityTheory.ThKW.ModulusFactorDefinition PositivityTheory.ThKW.ModulusDerivativeNormalisation
end PositivityTheory.ThKW.PhaseFourierInjectivity
end


