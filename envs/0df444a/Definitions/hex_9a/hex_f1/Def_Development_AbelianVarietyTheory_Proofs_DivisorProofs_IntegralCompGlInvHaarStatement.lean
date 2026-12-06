-- Prove2me | Definitions.hex_9a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCompGlInvHaarStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCompGlInvHaarStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:01:12.16849+00:00
-- url     : https://prove2.me/theorems/9af16b20-84b7-5e90-b6be-ee2d38f093dc
-- title:
--   Integral Comp Gl Inv Haar Statement
-- statement:
--   Definitions and structural lemmas for Integral Comp Gl Inv Haar Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCompGlInvHaarStatement.lean

import Mathlib
import Definitions.hex_d4.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCompGlInvHaar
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


