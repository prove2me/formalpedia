-- Prove2me | Definitions.hex_68.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompInfiniteIsotropicStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompInfiniteIsotropicStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T21:50:21.984263+00:00
-- url     : https://prove2.me/theorems/68cc989f-4bc9-5718-addd-9e4084e3eb2a
-- title:
--   Iwasawa Decomp Infinite Isotropic Statement
-- statement:
--   Definitions and structural lemmas for Iwasawa Decomp Infinite Isotropic Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaDecompInfiniteIsotropicStatement.lean

import Mathlib
import Definitions.hex_53.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompInfiniteIsotropic
import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)


