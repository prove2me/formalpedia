-- Prove2me | Definitions.hex_24.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultilinearMemSpan
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultilinearMemSpan
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T15:34:31.776779+00:00
-- url     : https://prove2.me/theorems/2428826d-8e2c-5490-a90a-dd1269ccf9e3
-- title:
--   Multilinear Mem Span
-- statement:
--   Definitions and structural lemmas for Multilinear Mem Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultilinearMemSpan.lean

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_c8.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicEmbeddingValuationNorm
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
open NumberField IsDedekindDomain GlobalTheory.FlatCM
namespace GlobalTheory.LieIndex
section Index
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable {C O W : Type} [Field C] [CommRing O] [Algebra O C] [AddCommGroup W] [Module C W] [Module O W]
  [IsScalarTower O C W]
end Index
end GlobalTheory.LieIndex


