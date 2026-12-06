-- Prove2me | Definitions.hex_8c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianTwistToHermitianStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianTwistToHermitianStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T23:07:12.057749+00:00
-- url     : https://prove2.me/theorems/8cdad69d-ace1-5ebe-b354-0ef31aa79af0
-- title:
--   Skew Hermitian Twist To Hermitian Statement
-- statement:
--   Definitions and structural lemmas for Skew Hermitian Twist To Hermitian Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewHermitianTwistToHermitianStatement.lean

import Mathlib
import Definitions.hex_ee.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianTwistToHermitian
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


