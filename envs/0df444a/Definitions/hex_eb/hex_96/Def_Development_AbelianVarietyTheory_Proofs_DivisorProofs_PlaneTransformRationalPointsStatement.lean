-- Prove2me | Definitions.hex_eb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneTransformRationalPointsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneTransformRationalPointsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:05:37.215138+00:00
-- url     : https://prove2.me/theorems/eb9697e8-789a-5349-8311-e3d54f8f8cc6
-- title:
--   Plane Transform Rational Points Statement
-- statement:
--   Definitions and structural lemmas for Plane Transform Rational Points Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneTransformRationalPointsStatement.lean

import Mathlib
import Definitions.hex_45.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneTransformRationalPoints
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneCo


