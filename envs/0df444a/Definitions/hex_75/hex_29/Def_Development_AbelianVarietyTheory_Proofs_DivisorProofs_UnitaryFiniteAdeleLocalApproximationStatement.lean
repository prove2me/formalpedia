-- Prove2me | Definitions.hex_75.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFiniteAdeleLocalApproximationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFiniteAdeleLocalApproximationStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T23:04:29.608221+00:00
-- url     : https://prove2.me/theorems/7529679f-859d-5056-bd62-e5ebb5ee3e0d
-- title:
--   Unitary Finite Adele Local Approximation Statement
-- statement:
--   Definitions and structural lemmas for Unitary Finite Adele Local Approximation Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFiniteAdeleLocalApproximationStatement.lean

import Mathlib
import Definitions.hex_43.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFiniteAdeleLocalApproximation
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK


