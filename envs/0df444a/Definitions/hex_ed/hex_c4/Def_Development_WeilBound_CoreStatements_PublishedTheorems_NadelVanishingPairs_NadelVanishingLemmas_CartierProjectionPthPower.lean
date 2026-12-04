-- Prove2me | Definitions.hex_ed.hex_c4.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_CartierProjectionPthPower
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_CartierProjectionPthPower
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T13:57:53.178485+00:00
-- url     : https://prove2.me/theorems/edc4432f-5c18-5607-8891-73840c5f8d9f
-- title:
--   Cartier Projection Pth Power
-- statement:
--   Definitions and structural lemmas for Cartier Projection Pth Power, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NadelVanishingPairs/NadelVanishingLemmas/CartierProjectionPthPower.lean

import Mathlib
import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Definitions.hex_bf.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDerivationEqIteratePrimeCharP
import Definitions.hex_67.hex_05.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_KernelDifferentialPthPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogDR
namespace GlobalTheory.ProjFn
def derEnd {K : Type} [Field K] (D : Derivation ℤ K K) : AddMonoid.End K :=
  D.toLinearMap.toAddMonoidHom
end GlobalTheory.ProjFn


