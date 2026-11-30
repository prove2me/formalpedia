-- Prove2me | Definitions.hex_4b.hex_31.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsCompactIntegralPointsFiniteAdelicAlgebraicGrou
-- name    : Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsCompactIntegralPointsFiniteAdelicAlgebraicGrou
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:05:18.217026+00:00
-- url     : https://prove2.me/theorems/4b314b59-4509-4dc0-a8ac-ea27e50454c3
-- title:
--   Is Compact Integral Points Finite Adelic Algebraic Grou
-- statement:
--   Definitions and structural lemmas for Is Compact Integral Points Finite Adelic Algebraic Grou, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IsCompactIntegralPointsFiniteAdelicAlgebraicGrou.lean

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open NumberField IsDedekindDomain
namespace GlobalTheory.IntegralPointsCompact
end GlobalTheory.IntegralPointsCompact


