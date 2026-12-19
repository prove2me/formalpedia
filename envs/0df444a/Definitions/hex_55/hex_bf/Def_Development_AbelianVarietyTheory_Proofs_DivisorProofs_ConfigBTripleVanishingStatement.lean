-- Prove2me | Definitions.hex_55.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleVanishingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleVanishingStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T23:16:18.25712+00:00
-- url     : https://prove2.me/theorems/55bf2a2b-1f4e-57d0-8339-afcb8f45114c
-- title:
--   Config BTriple Vanishing Statement
-- statement:
--   Definitions and structural lemmas for Config BTriple Vanishing Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBTripleVanishingStatement.lean

import Mathlib
import Definitions.hex_f4.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleVanishing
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


