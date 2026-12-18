-- Prove2me | Definitions.hex_5f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteInvarianceFirstOfPublished
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteInvarianceFirstOfPublished
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T12:07:47.148031+00:00
-- url     : https://prove2.me/theorems/5fa0cac0-b975-55c1-8d40-701428efc76f
-- title:
--   Infinite Invariance First Of Published
-- statement:
--   Definitions and structural lemmas for Infinite Invariance First Of Published, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InfiniteInvarianceFirstOfPublished.lean

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_09.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartThetaStatement
import Definitions.hex_eb.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartIntegralStatement
import Definitions.hex_59.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartUnfoldStatement
import Definitions.hex_04.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartFoldStatement
import Definitions.hex_ed.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartCompareStatement
import Definitions.hex_7b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarStabilizerTer
import Definitions.hex_15.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartEqualStatement
import Definitions.hex_32.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviSectionArchimedeanStatement
import Definitions.hex_52.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartProductStatement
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
namespace GlobalTheory.ThK.LemF
end GlobalTheory.ThK.LemF


