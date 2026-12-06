-- Prove2me | Definitions.hex_56.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeHermitianSignatureStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeHermitianSignatureStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T22:48:12.708662+00:00
-- url     : https://prove2.me/theorems/56eb7950-9bc2-5ad8-8514-d2ded957b187
-- title:
--   Witt Rank Le Hermitian Signature Statement
-- statement:
--   Definitions and structural lemmas for Witt Rank Le Hermitian Signature Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittRankLeHermitianSignatureStatement.lean

import Mathlib
import Definitions.hex_3e.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeHermitianSignature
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
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical


