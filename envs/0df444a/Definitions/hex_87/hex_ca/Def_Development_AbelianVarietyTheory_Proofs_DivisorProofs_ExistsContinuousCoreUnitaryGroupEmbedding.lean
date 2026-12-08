-- Prove2me | Definitions.hex_87.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousCoreUnitaryGroupEmbedding
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousCoreUnitaryGroupEmbedding
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-08T06:52:34.06917+00:00
-- url     : https://prove2.me/theorems/87cac87a-23a5-5c59-a1da-23cd93785dd7
-- title:
--   Exists Continuous Core Unitary Group Embedding
-- statement:
--   Definitions and structural lemmas for Exists Continuous Core Unitary Group Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsContinuousCoreUnitaryGroupEmbedding.lean

import Mathlib
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_41.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfFrameCols
import Definitions.hex_3e.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryAdelicPointPrescribedFrameImagesStatement
import Definitions.hex_b9.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemUnitaryRationalPointsOfFrameImagesRationalStatement
import Definitions.hex_86.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUnitaryAdelicOfFrameColumnsStatement
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine GlobalTheory.SphEis
open GlobalTheory.ResLine (IsHt SemiLat)
open GlobalTheory.Doubling (absE npow)
open Formalism.UG (cT bc)
namespace GlobalTheory.SphEis
end GlobalTheory.SphEis


