-- Prove2me | Definitions.hex_d2.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIntegralFinSumCompact
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIntegralFinSumCompact
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T19:24:52.554051+00:00
-- url     : https://prove2.me/theorems/d23d136c-d81e-5518-8164-27586ea6ec12
-- title:
--   Hol Atlas Integral Fin Sum Compact
-- statement:
--   Definitions and structural lemmas for Hol Atlas Integral Fin Sum Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolAtlasIntegralFinSumCompact.lean

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_e4.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSubOfIsFormStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set Matrix MeasureTheory
open GlobalTheory.HermFrame
open scoped ComplexOrder
namespace GlobalTheory.CxForm.IntegralSum
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n)
end GlobalTheory.CxForm.IntegralSum


