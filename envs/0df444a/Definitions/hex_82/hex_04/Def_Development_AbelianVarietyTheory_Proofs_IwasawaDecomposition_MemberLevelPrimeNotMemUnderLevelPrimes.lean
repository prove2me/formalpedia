-- Prove2me | Definitions.hex_82.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemberLevelPrimeNotMemUnderLevelPrimes
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemberLevelPrimeNotMemUnderLevelPrimes
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T09:46:22.48766+00:00
-- url     : https://prove2.me/theorems/8204e9db-0cd2-5c26-98ef-e27cd34b854d
-- title:
--   Member Level Prime Not Mem Under Level Primes
-- statement:
--   Definitions and structural lemmas for Member Level Prime Not Mem Under Level Primes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemberLevelPrimeNotMemUnderLevelPrimes.lean

import Mathlib
import Definitions.hex_fd.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneFiniteAdeleDetClassOfIsDetLift
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.FullDt ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.LevTwist
end GlobalTheory.Mem.LevTwist


