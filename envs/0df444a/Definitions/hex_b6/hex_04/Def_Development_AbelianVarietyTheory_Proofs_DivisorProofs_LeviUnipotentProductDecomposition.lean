-- Prove2me | Definitions.hex_b6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviUnipotentProductDecomposition
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviUnipotentProductDecomposition
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T13:20:48.326771+00:00
-- url     : https://prove2.me/theorems/b604906c-0fc6-56df-bde5-c3223812b52e
-- title:
--   Levi Unipotent Product Decomposition
-- statement:
--   Definitions and structural lemmas for Levi Unipotent Product Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviUnipotentProductDecomposition.lean

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_46.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviSectionMultiplicative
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.LeviComm
open Matrix GlobalTheory.LeviElem
end GlobalTheory.LeviComm


