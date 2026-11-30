-- Prove2me | Definitions.hex_4d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeLeKernelAddImage
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeLeKernelAddImage
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T14:11:06.688616+00:00
-- url     : https://prove2.me/theorems/4d519a53-043a-516d-bda6-ecbd7b46b6d4
-- title:
--   Degree Le Kernel Add Image
-- statement:
--   Definitions and structural lemmas for Degree Le Kernel Add Image, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeLeKernelAddImage.lean

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_b1.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFrameMapOfAppendStatement
import Definitions.hex_7e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexAppendLeMulStatement
import Definitions.hex_64.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogDetGramAppendLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
namespace GlobalTheory
end GlobalTheory


