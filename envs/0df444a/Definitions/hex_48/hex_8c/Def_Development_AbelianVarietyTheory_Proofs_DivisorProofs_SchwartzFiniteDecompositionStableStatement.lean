-- Prove2me | Definitions.hex_48.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFiniteDecompositionStableStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFiniteDecompositionStableStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:25:54.442259+00:00
-- url     : https://prove2.me/theorems/488c7247-3dfc-57ce-91ae-282418fce058
-- title:
--   Schwartz Finite Decomposition Stable Statement
-- statement:
--   Definitions and structural lemmas for Schwartz Finite Decomposition Stable Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFiniteDecompositionStableStatement.lean

import Mathlib
import Definitions.hex_53.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFiniteDecompositionStable
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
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


