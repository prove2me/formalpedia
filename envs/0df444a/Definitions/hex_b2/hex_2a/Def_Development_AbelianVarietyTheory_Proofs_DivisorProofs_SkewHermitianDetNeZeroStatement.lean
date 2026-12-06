-- Prove2me | Definitions.hex_b2.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianDetNeZeroStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianDetNeZeroStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:08:53.331426+00:00
-- url     : https://prove2.me/theorems/b22ada6b-b7c0-5f24-9981-fd1e1b0b13e7
-- title:
--   Skew Hermitian Det Ne Zero Statement
-- statement:
--   Definitions and structural lemmas for Skew Hermitian Det Ne Zero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewHermitianDetNeZeroStatement.lean

import Mathlib
import Definitions.hex_27.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianDetNeZero
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Idem3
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnipHaar


