-- Prove2me | Definitions.hex_35.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleSmallerGeometryConstantTermStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleSmallerGeometryConstantTermStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:03:54.336234+00:00
-- url     : https://prove2.me/theorems/35e5330c-a8ad-5739-96ff-52baec358f79
-- title:
--   Triple Smaller Geometry Constant Term Statement
-- statement:
--   Definitions and structural lemmas for Triple Smaller Geometry Constant Term Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleSmallerGeometryConstantTermStatement.lean

import Mathlib
import Definitions.hex_98.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleSmallerGeometryConstantTerm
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
open GlobalTheory.Doubling (absE)


