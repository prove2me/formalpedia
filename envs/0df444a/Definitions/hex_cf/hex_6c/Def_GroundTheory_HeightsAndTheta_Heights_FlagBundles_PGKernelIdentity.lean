-- Prove2me | Definitions.hex_cf.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PGKernelIdentity
-- name    : GroundTheory_HeightsAndTheta_Heights_FlagBundles_PGKernelIdentity
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T08:51:31.05489+00:00
-- url     : https://prove2.me/theorems/cf6c2eae-d5f3-457c-88c7-556eb430e070
-- title:
--   PGKernel Identity
-- statement:
--   Definitions and structural lemmas for PGKernel Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PGKernelIdentity.lean

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial Finset
def kernelSum {S : Type*} [CommRing S] (a b : S) (k : ℕ) : S :=
  ∑ j ∈ range k, (a ^ (2 * j + 1) * b ^ (2 * k - 1 - 2 * j) - a ^ (2 * j) * b ^ (2 * k - 2 * j))
section kernelSum
variable {S : Type*} [CommRing S]
end kernelSum
end GroundTheory.Heights₂.Heights.FlagBundles


