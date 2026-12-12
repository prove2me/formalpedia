-- Prove2me | Definitions.hex_4f.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralLocalDominatedStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralLocalDominatedStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:04:41.930459+00:00
-- url     : https://prove2.me/theorems/4f214e44-5cb2-5407-918a-406f90b43c41
-- title:
--   Theta Integral Local Dominated Statement
-- statement:
--   Definitions and structural lemmas for Theta Integral Local Dominated Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaIntegralLocalDominatedStatement.lean

import Mathlib
import Definitions.hex_77.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralLocalDominated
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


