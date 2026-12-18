-- Prove2me | Definitions.hex_7c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBEigenThetaTorusStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBEigenThetaTorusStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T02:22:34.695306+00:00
-- url     : https://prove2.me/theorems/7cff9d04-54fd-5d95-8158-aae7c2e6b1d1
-- title:
--   Config BEigen Theta Torus Statement
-- statement:
--   Definitions and structural lemmas for Config BEigen Theta Torus Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBEigenThetaTorusStatement.lean

import Mathlib
import Definitions.hex_7e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBEigenThetaTorus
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


