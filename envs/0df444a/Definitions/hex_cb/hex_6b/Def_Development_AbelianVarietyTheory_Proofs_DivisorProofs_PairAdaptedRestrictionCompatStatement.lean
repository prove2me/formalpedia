-- Prove2me | Definitions.hex_cb.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedRestrictionCompatStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedRestrictionCompatStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:15:58.837578+00:00
-- url     : https://prove2.me/theorems/cb6b40be-963e-5acc-beb4-53d5de7ce827
-- title:
--   Pair Adapted Restriction Compat Statement
-- statement:
--   Definitions and structural lemmas for Pair Adapted Restriction Compat Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAdaptedRestrictionCompatStatement.lean

import Mathlib
import Definitions.hex_c2.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedRestrictionCompat
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgFormApply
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


