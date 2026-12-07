-- Prove2me | Definitions.hex_40.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleStabilizerAbsFiniteEqOneStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleStabilizerAbsFiniteEqOneStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T10:01:42.373956+00:00
-- url     : https://prove2.me/theorems/405fc8f9-622e-5faf-8c91-37b980f8e54d
-- title:
--   Idele Stabilizer Abs Finite Eq One Statement
-- statement:
--   Definitions and structural lemmas for Idele Stabilizer Abs Finite Eq One Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleStabilizerAbsFiniteEqOneStatement.lean

import Mathlib
import Definitions.hex_c5.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleStabilizerAbsFiniteEqOne
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_e5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsInfEqOne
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


