-- Prove2me | Definitions.hex_ad.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAdelicActionRealCoordinatesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAdelicActionRealCoordinatesStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T20:47:39.684039+00:00
-- url     : https://prove2.me/theorems/ad09a45e-08b4-5ee0-8fbb-91d07d7bc37e
-- title:
--   Continuous Adelic Action Real Coordinates Statement
-- statement:
--   Definitions and structural lemmas for Continuous Adelic Action Real Coordinates Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousAdelicActionRealCoordinatesStatement.lean

import Mathlib
import Definitions.hex_79.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAdelicActionRealCoordinates
import Mathlib
import Definitions.hex_6f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix BoundedContinuousFunction ContDiff
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF MeasureTheory Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.RealWeil GlobalTheory.RealWeilF
open Classical


