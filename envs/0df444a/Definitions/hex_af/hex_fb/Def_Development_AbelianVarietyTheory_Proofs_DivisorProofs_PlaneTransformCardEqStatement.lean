-- Prove2me | Definitions.hex_af.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneTransformCardEqStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneTransformCardEqStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:15:48.781182+00:00
-- url     : https://prove2.me/theorems/affb3809-88f6-5885-a6d2-020a1af2fdf9
-- title:
--   Plane Transform Card Eq Statement
-- statement:
--   Definitions and structural lemmas for Plane Transform Card Eq Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneTransformCardEqStatement.lean

import Mathlib
import Definitions.hex_18.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneTransformCardEq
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


