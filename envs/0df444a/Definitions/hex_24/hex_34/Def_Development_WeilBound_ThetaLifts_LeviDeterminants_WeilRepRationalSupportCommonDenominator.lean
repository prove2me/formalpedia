-- Prove2me | Definitions.hex_24.hex_34.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_WeilRepRationalSupportCommonDenominator
-- name    : Development_WeilBound_ThetaLifts_LeviDeterminants_WeilRepRationalSupportCommonDenominator
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T20:20:48.812759+00:00
-- url     : https://prove2.me/theorems/24341c5f-ff7a-5f7a-9898-6cb8cc62ce35
-- title:
--   Weil Rep Rational Support Common Denominator
-- statement:
--   Definitions and structural lemmas for Weil Rep Rational Support Common Denominator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/WeilRepRationalSupportCommonDenominator.lean

import Definitions.hex_49.hex_28.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowHt
import Definitions.hex_03.hex_45.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowFin
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
open scoped Classical
namespace PositivityTheory.ThKF0
open Grow
end PositivityTheory.ThKF0


