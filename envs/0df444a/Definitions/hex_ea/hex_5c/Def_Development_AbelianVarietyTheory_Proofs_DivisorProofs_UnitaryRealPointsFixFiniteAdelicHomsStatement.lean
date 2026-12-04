-- Prove2me | Definitions.hex_ea.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryRealPointsFixFiniteAdelicHomsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryRealPointsFixFiniteAdelicHomsStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T01:34:23.060852+00:00
-- url     : https://prove2.me/theorems/ea5c79ad-9e4b-5865-a5e0-6b25e8788382
-- title:
--   Unitary Real Points Fix Finite Adelic Homs Statement
-- statement:
--   Definitions and structural lemmas for Unitary Real Points Fix Finite Adelic Homs Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryRealPointsFixFiniteAdelicHomsStatement.lean

import Mathlib
import Definitions.hex_b4.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryRealPointsFixFiniteAdelicHoms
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


