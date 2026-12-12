-- Prove2me | Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledPairDarbouxSeesawStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledPairDarbouxSeesawStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:53:10.903612+00:00
-- url     : https://prove2.me/theorems/30fb85d9-81b8-5d89-8fc0-c1f47e00ad2a
-- title:
--   Doubled Pair Darboux Seesaw Statement
-- statement:
--   Definitions and structural lemmas for Doubled Pair Darboux Seesaw Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledPairDarbouxSeesawStatement.lean

import Mathlib
import Definitions.hex_3e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledPairDarbouxSeesaw
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_72.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxC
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
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
open GlobalTheory.DblDatum


