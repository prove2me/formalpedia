-- Prove2me | Definitions.hex_ff.hex_db.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ThetaSumInvariantRationalUnitary
-- name    : Development_WeilBound_ThetaLifts_LeviDeterminants_ThetaSumInvariantRationalUnitary
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T15:53:24.531797+00:00
-- url     : https://prove2.me/theorems/ffdb389a-fddc-568f-a2a7-993f8f38a218
-- title:
--   Theta Sum Invariant Rational Unitary
-- statement:
--   Definitions and structural lemmas for Theta Sum Invariant Rational Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/ThetaSumInvariantRationalUnitary.lean

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_6c.hex_c6.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_WeilRepRationalDarbouxFixesThetaDistribution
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
noncomputable section
namespace PositivityTheory.ThKF0
end PositivityTheory.ThKF0


