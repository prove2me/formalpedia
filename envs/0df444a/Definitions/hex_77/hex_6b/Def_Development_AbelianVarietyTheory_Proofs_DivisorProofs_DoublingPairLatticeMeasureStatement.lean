-- Prove2me | Definitions.hex_77.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairLatticeMeasureStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairLatticeMeasureStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:21:53.924522+00:00
-- url     : https://prove2.me/theorems/776b0d21-bb95-5ff4-bcac-23fcda01eb91
-- title:
--   Doubling Pair Lattice Measure Statement
-- statement:
--   Definitions and structural lemmas for Doubling Pair Lattice Measure Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingPairLatticeMeasureStatement.lean

import Mathlib
import Definitions.hex_f6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairLatticeMeasure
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


