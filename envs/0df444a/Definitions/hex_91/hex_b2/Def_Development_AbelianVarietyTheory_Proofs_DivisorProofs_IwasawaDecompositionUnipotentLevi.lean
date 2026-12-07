-- Prove2me | Definitions.hex_91.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompositionUnipotentLevi
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompositionUnipotentLevi
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-07T22:17:57.875494+00:00
-- url     : https://prove2.me/theorems/91b2bec7-c0c0-5ca6-a896-bec915c0864f
-- title:
--   Iwasawa Decomposition Unipotent Levi
-- statement:
--   Definitions and structural lemmas for Iwasawa Decomposition Unipotent Levi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaDecompositionUnipotentLevi.lean

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_14.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicUnitaryFiniteInfiniteSplitStatement
import Definitions.hex_68.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompInfiniteIsotropicStatement
import Definitions.hex_d7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicLeviUnipotentSplitStatement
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
namespace GlobalTheory.ThK.IwasawaLine
end GlobalTheory.ThK.IwasawaLine


