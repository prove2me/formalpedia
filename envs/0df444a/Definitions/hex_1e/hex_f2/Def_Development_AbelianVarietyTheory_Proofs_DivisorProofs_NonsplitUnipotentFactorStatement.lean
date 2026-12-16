-- Prove2me | Definitions.hex_1e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonsplitUnipotentFactorStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonsplitUnipotentFactorStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T13:03:59.513486+00:00
-- url     : https://prove2.me/theorems/1ef27748-0a5c-57b9-af7d-cca85d4f760e
-- title:
--   Nonsplit Unipotent Factor Statement
-- statement:
--   Definitions and structural lemmas for Nonsplit Unipotent Factor Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonsplitUnipotentFactorStatement.lean

import Mathlib
import Definitions.hex_83.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonsplitUnipotentFactor
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)


