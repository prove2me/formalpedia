-- Prove2me | Definitions.hex_5c.hex_43.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ThetaBasicOf
-- name    : Development_WeilBound_ThetaLifts_LeviDeterminants_ThetaBasicOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:31:20.391302+00:00
-- url     : https://prove2.me/theorems/5c43cb1f-d98f-5aa6-bffb-6ba0558df161
-- title:
--   Theta Basic Of
-- statement:
--   Definitions and structural lemmas for Theta Basic Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/ThetaBasicOf.lean

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a8.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibilityStatement
import Definitions.hex_ff.hex_db.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ThetaSumInvariantRationalUnitary
import Definitions.hex_28.hex_54.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ThetaGrow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
namespace PositivityTheory.ThKF0
end PositivityTheory.ThKF0


