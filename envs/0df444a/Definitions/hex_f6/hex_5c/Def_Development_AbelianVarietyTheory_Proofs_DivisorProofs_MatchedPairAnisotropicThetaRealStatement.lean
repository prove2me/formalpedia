-- Prove2me | Definitions.hex_f6.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairAnisotropicThetaRealStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairAnisotropicThetaRealStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T11:51:08.204252+00:00
-- url     : https://prove2.me/theorems/f65ccad7-0909-59d0-a4e7-d0b44103be75
-- title:
--   Matched Pair Anisotropic Theta Real Statement
-- statement:
--   Definitions and structural lemmas for Matched Pair Anisotropic Theta Real Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedPairAnisotropicThetaRealStatement.lean

import Mathlib
import Definitions.hex_21.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairAnisotropicThetaReal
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
open scoped TensorProduct NNReal Matrix ContDiff
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK


