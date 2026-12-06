-- Prove2me | Definitions.hex_57.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousOneParameterUnitaryCoordinateAction
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousOneParameterUnitaryCoordinateAction
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T02:47:35.281848+00:00
-- url     : https://prove2.me/theorems/573e04a2-2842-50d7-87ea-67e954e96450
-- title:
--   Continuous One Parameter Unitary Coordinate Action
-- statement:
--   Definitions and structural lemmas for Continuous One Parameter Unitary Coordinate Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContinuousOneParameterUnitaryCoordinateAction.lean

import Mathlib
import Definitions.hex_e1.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ArchActOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.ArchUniq GlobalTheory.ArchUniq.Coord GlobalTheory.ArchLine
open scoped Matrix Classical SchwartzMap
namespace GlobalTheory.ArchLine
end GlobalTheory.ArchLine


